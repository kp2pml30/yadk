"""Copy of ../R2.3/mkmm0.py that keeps multi-line `--|` docs. Extract the public interface (imports as .mm0, defs, pub theorem statements) of an .mm1 file."""
import re, sys
src = open(sys.argv[1]).read()
out = []
for m in re.finditer(r'(?ms)^(import "[^"]*\.mm1";|(?:--\|[^\n]*\n)+(?=(?:def|pub theorem))|def .*?\$;|pub theorem .*?\$ =|delimiter[^\n]*)', src):
    t = m.group(0)
    if t.startswith('import'): t = t.replace('.mm1"', '.mm0"')
    elif t.startswith('pub theorem'): t = t[4:-2].rstrip() + ';'
    out.append(t.rstrip('\n'))
open(sys.argv[2], 'w').write('\n'.join(out) + '\n')
