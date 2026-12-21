"""
Run tools/tests/test_mkmm0.py against tools/mkmm0.scm.

Every input of the test goes through both programs; exit status, stdout, stderr and the output
file must agree byte for byte before the test's own assertions run on the Lisp result.
"""

import subprocess
import unittest
from pathlib import Path

import test_mkmm0

root = Path(__file__).resolve().parents[2]

python_generate = test_mkmm0.Mkmm0Test.generate


def snapshot(path):
	return path.read_bytes() if path.exists() else None


def restore(path, data):
	if data is None:
		path.unlink(missing_ok=True)
	else:
		path.write_bytes(data)


def generate(self, text):
	before = snapshot(self.out)
	expected = python_generate(self, text)
	expected_out = snapshot(self.out)
	restore(self.out, before)
	result = subprocess.run(
		['ya-lisp', 'tools/mkmm0.scm', self.src, self.out],
		check=False,
		cwd=root,
		capture_output=True,
		text=True,
	)
	self.assertEqual(
		(result.returncode, result.stdout, result.stderr, snapshot(self.out)),
		(expected.returncode, expected.stdout, expected.stderr, expected_out),
	)
	return result


test_mkmm0.Mkmm0Test.generate = generate

if __name__ == '__main__':
	unittest.main(module=test_mkmm0)
