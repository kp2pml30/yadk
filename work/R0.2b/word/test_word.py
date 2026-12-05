import unittest
import word


class TestCircuit(unittest.TestCase):
    def test_add(self):
        for x, y in [(0, 0), (7, 1), (15, 15), (11, 13)]:
            self.assertEqual(word.add_trace(x, y, 4), (x + y) % 16)

    def test_mul(self):
        for x in range(16):
            for y in range(16):
                self.assertEqual(word.mul_trace(x, y, 4)[-1], (x * y) % 16)
