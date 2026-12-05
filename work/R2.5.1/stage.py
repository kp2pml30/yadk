"""Stage pinned producer inputs: R2.3.2-hello's import closure rule, written here, plus its trace interface."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from subprocess import run
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
WORK = HERE.parent
HELLO = WORK / 'R2.3.2-hello'


def producer():
    spec = spec_from_file_location('hello_stage', HELLO / 'stage.py')
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def write(dest, data):
    if dest.resolve() != dest or HERE not in dest.parents:
        raise ValueError(f'Unsafe stage destination {dest}')
    dest.parent.mkdir(parents=True, exist_ok=True)
    if not dest.exists() or dest.read_bytes() != data:
        dest.write_bytes(data)


def main():
    mod = producer()
    files, inputs = mod.closure()
    if mod.manifest(inputs) != (HERE / 'stage.sha256').read_text():
        raise ValueError('Producer input set or SHA-256 changed; refusing to stage')
    for path, data in files.items():
        write(HERE / 'stage' / path, data)
        if path.parts[0] == 'R0.2b':
            run(['cmp', '--', HERE / 'stage' / path, WORK / path], check=True)
    pins = {}
    for line in (HERE / 'source.sha256').read_text().splitlines():
        digest, name = line.split('  ')
        pins[name] = digest
    for name, digest in pins.items():
        data = (WORK / name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f'Pinned producer interface changed: {name}')
        write(HERE / 'source' / Path(name).name, data)
    print(f'Staged {len(files)} closure files ({sum(p.parts[0] == "R0.2b" for p in files)} byte-identical R0.2b) '
          f'and {len(pins)} pinned R2.3.2-hello source files', flush=True)


if __name__ == '__main__':
    main()
