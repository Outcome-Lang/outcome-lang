import base64
import hashlib
import json
import os
from pathlib import Path
import tempfile
import threading
import unittest
import urllib.error
import urllib.parse
import urllib.request
from unittest.mock import patch

import bridge as b

TRACK = "spotify:track:" + "a" * 22
PLAYLIST = "spotify:playlist:" + "b" * 22


class AdapterTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.env = patch.dict(os.environ, SPOLTIFY_DATA=self.temp.name)
        self.env.start()

    def tearDown(self):
        self.env.stop()
        self.temp.cleanup()

    def test_rename_preserves_legacy_profile_and_explicit_overrides(self):
        root = Path(self.temp.name)
        with patch.dict(os.environ, LOCALAPPDATA=str(root), SPOLTIFY_DATA="", CADENCE_DATA=""):
            self.assertEqual(b.data_dir(), root / "Spoltify")
            legacy = root / "Cadence"
            legacy.mkdir()
            (legacy / "credentials.bin").write_bytes(b"existing encrypted envelope")
            self.assertEqual(b.data_dir(), legacy)
            self.assertFalse((root / "Spoltify").exists())
            (root / "Spoltify").mkdir()
            self.assertEqual(b.data_dir(), root / "Spoltify")
            with patch.dict(os.environ, CADENCE_DATA=str(root / "custom-old")):
                self.assertEqual(b.data_dir(), root / "custom-old")
                with patch.dict(os.environ, SPOLTIFY_DATA=str(root / "custom-new")):
                    self.assertEqual(b.data_dir(), root / "custom-new")

    def test_liked_playback_keeps_full_collection_and_clicked_track(self):
        def reply(path, *args):
            if path == '/me': return {'id': 'listener'}
            if path == '/me/player/devices': return {'devices': [
                {'name': 'Spotify desktop', 'id': 'other', 'is_active': True},
                {'name': 'Spoltify', 'id': 'local'}]}
            return {}
        with patch.object(b, 'api', side_effect=reply) as api:
            b.dispatch('play_context', '', json.dumps({'kind':'tracks','track':TRACK,'shuffle':'keep'}))
        self.assertEqual(api.call_args.args, ('/me/player/play?device_id=local', 'PUT',
            {'context_uri':'spotify:user:listener:collection', 'offset':{'uri':TRACK}}))
        self.assertFalse(any('/me/tracks' in c.args[0] or '/shuffle' in c.args[0] for c in api.call_args_list))

    def test_playlist_shuffle_targets_only_spoltify(self):
        def reply(path, *args):
            return {'devices':[{'name':'Spoltify','id':'local','is_active':True}]} if path == '/me/player/devices' else {}
        with patch.object(b, 'api', side_effect=reply) as api:
            b.dispatch('play_context', PLAYLIST, json.dumps({'kind':'playlist','shuffle':'on'}))
        self.assertEqual([c.args for c in api.call_args_list[1:]], [
            ('/me/player/shuffle?device_id=local&state=true', 'PUT'),
            ('/me/player/play?device_id=local', 'PUT', {'context_uri':PLAYLIST})])

    def test_album_track_offset_preserves_album_context(self):
        album = 'spotify:album:' + 'c'*22
        with patch.object(b, 'api', return_value={'devices':[{'name':'Spoltify','id':'local'}]}) as api:
            b.play_context(album, {'kind':'album','track':TRACK})
        self.assertEqual(api.call_args.args[2], {'context_uri':album,'offset':{'uri':TRACK}})

    def test_context_playback_refuses_missing_ambiguous_or_restricted_device(self):
        for devices in [[], [{'name':'Spotify','id':'other'}],
                        [{'name':'Spoltify','id':'x','is_restricted':True}],
                        [{'name':'Spoltify','id':'x'},{'name':'Spoltify','id':'y'}],
                        [{'name':'Spoltify','id':'x','is_active':True},{'name':'Spoltify','id':'y'}]]:
            with self.subTest(devices=devices), patch.object(b, 'api', return_value={'devices':devices}) as api:
                with self.assertRaises(b.BridgeError): b.play_context(PLAYLIST, {'kind':'playlist'})
                self.assertTrue(all(len(c.args)==1 for c in api.call_args_list))

    def test_context_playback_validates_uri_before_playing(self):
        with patch.object(b, 'api') as api:
            for context,spec in [('https://bad.invalid',{'kind':'playlist'}),
                                 (PLAYLIST,{'kind':'playlist','track':'spotify:album:'+'a'*22}),
                                 (PLAYLIST,{'kind':'playlist','shuffle':'smart'})]:
                with self.assertRaises(b.BridgeError): b.play_context(context,spec)
            api.assert_not_called()

    @unittest.skipUnless(os.name == "nt", "Windows credential storage")
    def test_dpapi_keeps_credentials_out_of_plaintext(self):
        secret = {"refresh_token": "test-refresh-never-in-plaintext", "soloist_key": "test-player-key"}
        b.save_config(secret)
        raw = (Path(self.temp.name) / "credentials.bin").read_bytes()
        self.assertNotIn(b"test-refresh", raw)
        self.assertNotIn(b"test-player", raw)
        self.assertEqual(b.load_config(), secret)

    def test_current_library_write_endpoints(self):
        with patch.object(b, "api", return_value={}) as api:
            b.dispatch("save", TRACK)
            self.assertEqual(api.call_args.args, ("/me/library?uris=" + urllib.parse.quote(TRACK, safe=""), "PUT"))
            b.dispatch("unsave", TRACK)
            self.assertEqual(api.call_args.args[1], "DELETE")

    def test_playlist_creation_is_private_and_uses_me_endpoint(self):
        with patch.object(b, "api", return_value={"name": "Evening"}) as api:
            b.dispatch("create_playlist", "Evening")
            self.assertEqual(api.call_args.args[0:2], ("/me/playlists", "POST"))
            self.assertFalse(api.call_args.args[2]["public"])

    def test_playlist_picker_pages_and_adds_to_selected_playlist(self):
        with patch.object(b, "api", return_value={"items": [], "next": "next"}) as api:
            result = b.dispatch("playlist_choices", "", "50")
            self.assertEqual(api.call_args.args[0], "/me/playlists?limit=50&offset=50")
            self.assertEqual(result["kind"], "page")
            self.assertTrue(result["more"])
        with patch.object(b, "api", return_value={}) as api:
            b.dispatch("add_playlist", TRACK, PLAYLIST)
            self.assertEqual(api.call_args.args, ("/playlists/" + "b" * 22 + "/items", "POST", {"uris": [TRACK]}))

    def test_playlist_removal_uses_new_items_payload(self):
        with patch.object(b, "api", return_value={}) as api:
            b.dispatch("remove_playlist", TRACK, PLAYLIST)
            self.assertEqual(api.call_args.args, ("/playlists/" + "b" * 22 + "/items", "DELETE", {"items": [{"uri": TRACK}]}))

    def test_playlist_item_shape_and_unavailable_items(self):
        response = {"next": None, "items": [{"item": {"uri": TRACK, "name": "Song", "type": "track"}}, {"item": None}]}
        with patch.object(b, "api", return_value=response) as api:
            page = b.browse("playlist", PLAYLIST, 50)
            self.assertIn("/items?limit=50&offset=50", api.call_args.args[0])
            self.assertEqual(len(page["items"]), 1)
            self.assertEqual(page["items"][0]["name"], "Song")

    def test_search_uses_ten_per_type_and_encodes_query(self):
        with patch.object(b, "api", return_value={"tracks": {"items": [], "next": "next"}}) as api:
            page = b.browse("search", 'a & "b"', 10)
            params = urllib.parse.parse_qs(urllib.parse.urlsplit(api.call_args.args[0]).query)
            self.assertEqual(params["q"], ['a & "b"'])
            self.assertEqual(params["limit"], ["10"])
            self.assertEqual(page["step"], 10)
            self.assertTrue(page["more"])

    def test_page_and_artwork_are_bounded(self):
        items = [{"track": {"uri": TRACK, "name": "x", "images": [
            {"url": "https://i.scdn.co/large", "width": 640},
            {"url": "https://i.scdn.co/small", "width": 64},
            {"url": "https://i.scdn.co/medium", "width": 160}]}}] * 1000
        with patch.object(b, "api", return_value={"items": items, "next": "next"}):
            page = b.browse("tracks", "", 0)
            self.assertEqual(len(page["items"]), 50)
            self.assertEqual(page["items"][0]["cover"], "https://i.scdn.co/medium")

    def test_uri_validation_rejects_paths_and_wrong_types(self):
        for uri in ("https://evil.invalid", "spotify:playlist:../../me", TRACK + "?x", ""):
            with self.assertRaises(b.BridgeError):
                b.spotify_id(uri)
        with self.assertRaises(b.BridgeError):
            b.spotify_id(PLAYLIST, "track")

    def test_logout_preserves_player_configuration(self):
        cfg = {"access_token": "x", "refresh_token": "y", "client_id": "z", "soloist_key": "k"}
        with patch.object(b, "load_config", return_value=cfg), patch.object(b, "save_config") as save:
            b.dispatch("logout")
            self.assertEqual(save.call_args.args[0], {"soloist_key": "k"})

    def test_401_refreshes_once_without_replaying_other_errors(self):
        config = {"refresh_token": "r", "access_token": "a", "client_id": "c", "expires_at": 10**12}
        unauthorized = urllib.error.HTTPError(b.API + "/me", 401, "Unauthorized", {}, None)
        with patch.object(b, "load_config", return_value=config), patch.object(b, "save_config"), \
             patch.object(b, "request_json", side_effect=[unauthorized, {"access_token": "renewed"}, {"ok": 1}]) as request:
            self.assertEqual(b.api("/me"), {"ok": 1})
            self.assertEqual(request.call_count, 3)
            self.assertEqual(request.call_args.args[3]["Authorization"], "Bearer renewed")

    def test_rate_limit_cooldown_avoids_network(self):
        (Path(self.temp.name) / "retry-after").write_text(str(b.time.time() + 100))
        with patch.object(b, "request_json") as request:
            with self.assertRaisesRegex(b.BridgeError, "rate limit"):
                b.api("/me/tracks")
            request.assert_not_called()

    def test_access_denial_is_actionable_and_does_not_leak_response(self):
        error = urllib.error.HTTPError(b.API, 403, "secret body", {}, None)
        config = {"refresh_token": "secret-refresh", "access_token": "secret-access", "expires_at": 10**12}
        with patch.object(b, "load_config", return_value=config), patch.object(b, "request_json", side_effect=error):
            with self.assertRaisesRegex(b.BridgeError, "app access") as ctx:
                b.api("/me/tracks")
            self.assertNotIn("secret", str(ctx.exception))

    def test_pkce_and_callback_state_over_real_loopback(self):
        observed = {}
        errors = []
        threads = []
        def browser(url):
            query = urllib.parse.parse_qs(urllib.parse.urlsplit(url).query)
            observed.update(query)
            def callbacks():
                try:
                    invalid = b.REDIRECT + "?code=fake&state=wrong"
                    try:
                        urllib.request.urlopen(invalid, timeout=2)
                        errors.append("Invalid state accepted")
                    except urllib.error.HTTPError as e:
                        if e.code != 400:
                            errors.append(str(e.code))
                    valid = b.REDIRECT + "?" + urllib.parse.urlencode({"code": "test-code", "state": query["state"][0]})
                    with urllib.request.urlopen(valid, timeout=2) as response:
                        self.assertEqual(response.status, 200)
                except Exception as e:
                    errors.append(str(e))
            thread = threading.Thread(target=callbacks)
            threads.append(thread)
            thread.start()
        def exchange(url, method, body, **kwargs):
            self.assertEqual(url, b.TOKEN)
            self.assertEqual(body["code"], "test-code")
            challenge = base64.urlsafe_b64encode(hashlib.sha256(body["code_verifier"].encode()).digest()).rstrip(b"=").decode()
            self.assertEqual(challenge, observed["code_challenge"][0])
            self.assertEqual(observed["code_challenge_method"], ["S256"])
            return {"access_token": "a", "refresh_token": "r"}
        with patch.object(b.webbrowser, "open", side_effect=browser), patch.object(b, "request_json", side_effect=exchange), \
             patch.object(b, "load_config", return_value={}), patch.object(b, "save_config"):
            self.assertTrue(b.login("a" * 32)["connected"])
        for thread in threads:
            thread.join(3)
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
