"""Run the two-program delegation example with temporary host-owned credentials.

Usage: python3 examples/delegation/demo.py OLCOORD_EXE OL_EXE
"""
import importlib.util
from pathlib import Path
import sys
import unittest


if len(sys.argv) != 3:
    raise SystemExit("usage: demo.py OLCOORD_EXE OL_EXE")
source = Path(__file__).resolve().parents[2] / "runtime" / "test" / "delegation_http_checks.py"
spec = importlib.util.spec_from_file_location("delegation_integration", source)
integration = importlib.util.module_from_spec(spec)
spec.loader.exec_module(integration)
suite = unittest.TestSuite([integration.CoordinatorHTTP("test_two_real_sandboxed_ol_programs")])
result = unittest.TextTestRunner(verbosity=2).run(suite)
if result.wasSuccessful():
    print("Two sandboxed OL programs committed two protected local effects; the shared ancestor rejected a third.")
    print("Credentials and grant tokens stayed in the host runner and net port.")
raise SystemExit(0 if result.wasSuccessful() else 1)
