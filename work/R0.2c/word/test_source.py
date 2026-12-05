import unittest
from source import load, arithmetic

class Source(unittest.TestCase):
    def test_read_dense_proofs(self):
        for op in ('add','mul'):
            rows=load(op,8)
            self.assertEqual(load(op,1),rows[:1])
            for row in rows:
                a,b,m,r,proof=row
                self.assertEqual((a+b if op=='add' else a*b)%m,r)
                v,p=arithmetic(op,row)
                self.assertEqual(v[0],proof[1][0]); self.assertEqual(p[0],'eqtr')

    def test_bad_rewrite(self):
        row=list(load('add',1)[0]); row[-1]=list(row[-1]); row[-1][1]=('eqtr','addb00',row[-1][1][2]);
        with self.assertRaises(ValueError): arithmetic('add',row)

if __name__=='__main__': unittest.main()
