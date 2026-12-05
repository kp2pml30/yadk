"""Negative controls: altered copies of the joined spec that mm0-c must reject."""
s = open('build/sum.flat.mm0').read()
cases = {
    # drop the distinct-address hypothesis of the headline theorem
    'no-hne': ("theorem sumSafe (V: class) (asum aret: set) (hL: $ sumLaws V $) (hne: $ ~ asum =s aret $):",
               "theorem sumSafe (V: class) (asum aret: set) (hL: $ sumLaws V $):"),
    # weaken the n /= 0 premise of the predecessor law
    'weak-law': ("A. d2 (wNum V N c1 u -> wNum V N cz z -> ~ n =s z ->", "A. d2 (wNum V N c1 u -> wNum V N cz z -> n =s n ->"),
}
for name, (old, new) in cases.items():
    assert s.count(old) == 1, name
    open(f'controls/{name}.flat.mm0', 'w').write(s.replace(old, new))
