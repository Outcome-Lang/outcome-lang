import hashlib
import io
import os
from pathlib import Path
import struct
import tempfile
import unittest
from unittest.mock import patch
import zipfile

import bridge
import soloist_install as installer


def executable(machine=0x8664):
    data = bytearray(90)
    data[:2] = b"MZ"
    struct.pack_into("<I", data, 60, 64)
    data[64:68] = b"PE\0\0"
    struct.pack_into("<H", data, 68, machine)
    struct.pack_into("<H", data, 88, 0x20b)
    return bytes(data)


def archive(entries=None):
    output = io.BytesIO()
    with zipfile.ZipFile(output, "w", zipfile.ZIP_DEFLATED) as z:
        for name, data in (entries if entries is not None else [("soloist.exe", executable()), ("THIRD_PARTY_LICENSES.txt", b"Notices")]):
            z.writestr(name, data)
    return output.getvalue()


class Response(io.BytesIO):
    status = 200
    def __init__(self, data, headers=None, url=installer.URL):
        super().__init__(data)
        self.headers = headers or {}
        self.url = url
    def geturl(self):
        return self.url


class InstallerTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

    def test_official_origin_and_bounded_streaming(self):
        data = archive()
        with patch.object(installer.urllib.request, "build_opener") as opener:
            opener.return_value.open.return_value = Response(data, {"Content-Length": str(len(data))})
            digest = installer.download(self.root / "download.zip")
            request = opener.return_value.open.call_args.args[0]
            self.assertEqual(request.full_url, installer.URL)
            self.assertIsInstance(opener.call_args.args[0], installer.NoRedirect)
            self.assertEqual(digest, hashlib.sha256(data).hexdigest())
            self.assertEqual((self.root / "download.zip").read_bytes(), data)

    def test_rejects_incomplete_oversized_and_redirected_responses(self):
        for response in (Response(b"short", {"Content-Length": "9"}),
                         Response(b"short", {"Content-Length": "100"}),
                         Response(b"longer than the limit"),
                         Response(b"x", url="https://example.invalid/player.zip")):
            with self.subTest(response=response), patch.object(installer, "MAX_DOWNLOAD", 10), \
                 patch.object(installer.urllib.request, "build_opener") as opener:
                opener.return_value.open.return_value = response
                with self.assertRaises(installer.InstallError):
                    installer.download(self.root / "download.zip")

    def test_rejects_download_deadline(self):
        with patch.object(installer.time, "monotonic", side_effect=[0, 121]), \
             patch.object(installer.urllib.request, "build_opener") as opener:
            opener.return_value.open.return_value = Response(b"never read")
            with self.assertRaisesRegex(installer.InstallError, "too long"):
                installer.download(self.root / "download.zip")

    def test_extracts_player_and_retains_license_notices(self):
        source = self.root / "download.zip"
        source.write_bytes(archive())
        target = self.root / "ready"
        target.mkdir()
        installer.extract(source, target)
        self.assertEqual((target / "soloist.exe").read_bytes(), executable())
        self.assertEqual((target / "THIRD_PARTY_LICENSES.txt").read_bytes(), b"Notices")

    def test_rejects_paths_links_duplicate_files_wrong_architecture_and_expansion(self):
        link = zipfile.ZipInfo("soloist.exe")
        link.external_attr = 0o120777 << 16
        cases = [[("../outside.exe", b"bad")], [("C:/outside.exe", b"bad")],
                 [("soloist.exe", executable()), ("soloist.exe", executable())],
                 [(link, b"outside.exe")], [("soloist.exe", executable(0x14c))],
                 [("soloist.exe", b"not an executable")], [("soloist.exe", executable() + b"x" * 200)]]
        for index, entries in enumerate(cases):
            with self.subTest(index=index), patch.object(installer, "MAX_EXTRACTED", 200):
                source = self.root / "download.zip"
                source.write_bytes(archive(entries))
                target = self.root / str(index)
                target.mkdir()
                with self.assertRaises(installer.InstallError):
                    installer.extract(source, target)
        self.assertFalse((self.root / "outside.exe").exists())

    @unittest.skipUnless(os.name == "nt", "Windows player installer")
    def test_upgrade_and_failed_download_keep_previous_build_and_cleanup_staging(self):
        def download(data):
            def write(path):
                path.write_bytes(data)
                return hashlib.sha256(data).hexdigest()
            return write
        with patch.object(installer, "download", side_effect=download(archive())):
            old = installer.install(self.root)
            self.assertEqual(installer.install(self.root), old)
        new_bytes = executable() + b"new version"
        with patch.object(installer, "download", side_effect=download(archive([("soloist.exe", new_bytes)]))):
            new = installer.install(self.root)
        self.assertNotEqual(old, new)
        with patch.object(installer, "download", side_effect=installer.InstallError("Offline")):
            with self.assertRaises(installer.InstallError):
                installer.install(self.root)
        self.assertEqual(old.read_bytes(), executable())
        self.assertEqual(new.read_bytes(), new_bytes)
        self.assertFalse(list((self.root / "soloist-runtime").glob(".install-*")))

    def test_setup_requires_key_before_downloading_and_preserves_config_on_failure(self):
        with patch.object(bridge, "load_config", return_value={}), \
             patch.object(bridge, "save_config") as save, patch.object(installer, "install") as install:
            with self.assertRaisesRegex(bridge.BridgeError, "API key"):
                bridge.dispatch("soloist")
            install.assert_not_called()
            save.assert_not_called()
        config = {"soloist_key": "private-key", "soloist_exe": "old.exe", "refresh_token": "token"}
        with patch.object(bridge, "load_config", return_value=config.copy()), \
             patch.object(bridge, "save_config") as save, \
             patch.object(installer, "install", side_effect=installer.InstallError("Offline")):
            with self.assertRaisesRegex(bridge.BridgeError, "Offline"):
                bridge.dispatch("soloist")
            save.assert_not_called()

    def test_setup_reuses_saved_key_and_manual_path_without_download(self):
        config = {"soloist_key": "private-key", "refresh_token": "token"}
        exe = self.root / "soloist.exe"
        exe.write_bytes(executable())
        with patch.object(bridge, "load_config", side_effect=lambda: config.copy()), \
             patch.object(bridge, "save_config") as save, patch.object(installer, "install", return_value=exe) as install:
            result = bridge.dispatch("soloist")
            self.assertNotIn("private-key", str(result))
            self.assertEqual(save.call_args.args[0], dict(config, soloist_exe=str(exe)))
            install.assert_called_once()
            install.reset_mock()
            bridge.dispatch("soloist", str(exe), "new-key")
            install.assert_not_called()
            self.assertEqual(save.call_args.args[0]["soloist_key"], "new-key")


if __name__ == "__main__":
    unittest.main()
