"""Check the SSA name resolver and demand rejection at the changed typing proof."""
import copy
import re
import subprocess
from pathlib import Path

from elaborate_sum import emit
from sum_source import BLOCKS

ROOT = Path(__file__).resolve().parent
COMPILER = ROOT / '../../tools/bin/mm0-rs'


def change_arm(direct=None, indirect=None):
    blocks = copy.deepcopy(BLOCKS)
    params, rows = blocks['asum']
    _, c, left, right = rows[-1]
    left = (*left[:-1], indirect) if indirect else left
    right = (*right[:-1], direct) if direct else right
    blocks['asum'] = params, (*rows[:-1], ('branch', c, left, right))
    return blocks


def check_rejected(name, blocks):
    # Isolate the static certificate: a source/runtime bridge failure alone is insufficient
    full = emit(blocks)
    text = full.split('pub theorem sum_syntax:', 1)[0]
    text = text.replace('import "sumJumps.mm1";', '').replace('"typing.mm1"', '"../yair/typing.mm1"')
    text = re.sub(r'^def \w+_run .*?;\n', '', text, flags=re.M)
    source = ROOT / 'controls' / f'{name}.mm1'
    source.write_text(text)
    run = subprocess.run([COMPILER, 'compile', '-W', source, ROOT / 'build' / f'{name}.mmb'],
                         capture_output=True, text=True)
    log = re.sub(r'\x1b\[[0-9;]*m', '', run.stdout + run.stderr)
    (ROOT / 'controls' / f'{name}.log').write_text(log)
    if run.returncode == 0 or 'theorem asum_checks contains sorry' not in log or 'failed to unify' not in log:
        raise AssertionError(f'{name}: expected failed proof of asum_checks; see controls/{name}.log')


def main():
    assert emit(BLOCKS) == (ROOT / 'yair/sumTyping.mm1').read_text(), 'stale generated SSA certificate'
    check_rejected('arity-direct', change_arm(direct=('direct', 'asum', 'p2', 'n2', 'acc2')))
    check_rejected('type-indirect', change_arm(indirect=('indirect', 'ret', 'ret')))
    for name in ('unknown', 'x'):
        try:
            emit(change_arm(indirect=('indirect', 'ret', name)))
        except ValueError as err:
            assert str(err) == f'asum: undefined SSA name {name}'
        else:
            raise AssertionError(f'unbound or sibling-branch name {name} accepted')
    for k in (0, 1 << 64):
        blocks = copy.deepcopy(BLOCKS)
        params, (z, done, (br, cond, left, (ld, *right))) = blocks['asum']
        blocks['asum'] = params, (z, done, (br, cond, left, ((*ld[:3], k, *ld[4:]), *right)))
        try:
            emit(blocks)
        except ValueError as err:
            assert str(err) == 'load byte count does not fit the address width'
        else:
            raise AssertionError(f'invalid byte count {k} accepted')
    for name in ('n', 'st', 'bad-name', '_'):
        blocks = copy.deepcopy(BLOCKS)
        params, (first, *rows) = blocks['asum']
        blocks['asum'] = params, ((name, *first[1:]), *rows)
        try:
            emit(blocks)
        except ValueError as err:
            assert str(err) == f'asum: invalid or shadowing definition {name}'
        else:
            raise AssertionError(f'illegal binder {name} accepted')
    blocks = copy.deepcopy(BLOCKS)
    params, ops = blocks['asum']
    blocks['asum'] = (('st', 64), *params[1:]), ops
    try:
        emit(blocks)
    except ValueError as err:
        assert str(err) == 'asum: invalid or shadowing definition st'
    else:
        raise AssertionError('formal parameter shadows implicit state')
    blocks = copy.deepcopy(BLOCKS)
    blocks['_'] = blocks.pop('aret')
    try:
        emit(blocks)
    except ValueError as err:
        assert str(err) == 'invalid block name _'
    else:
        raise AssertionError('reserved block name _ accepted')
    print('SSA controls: 2 MM1 typing proofs rejected, 8 invalid names and 2 byte counts rejected')


if __name__ == '__main__':
    main()
