"""Predicate for tools/match-lean-mutants-deposit.py against the STATEMENT: the frozen statement in statement/ (statement-v1 = 961cd6e;
`PPStatement.Holds` in Statement.lean has fields d1 and d2), PPStatement/Properties.lean:

  D1_DepositNote   : forall pub w, DAccepts pub w -> pub.commitment = w.commitment H pub.tokenId pub.value
  D2_DepositComplete: forall ah ds token value ctx, token < 2^160 -> value < 2^128 -> ah <> 0 -> ds <> 0 ->
                      DAccepts <(w.commitment H token value), token, value, ctx> <ah, ds>
  with w.commitment = h2 pre label, pre = h4 ah token value 0, label = h2 pre ds (Basic.lean).

forbidden(inputs, output, deployed_output): an accepted assignment (pub = (output, tokenId, value, context), w = (noteAddressHash,
depositSecret)) is forbidden iff D1 is violated: output != commitment(...). Range violations are NOT forbidden by D1 (D1 only
constrains the commitment); this is why range-check mutants are not told apart by this predicate.
expected_output(inputs): the commitment D1 requires (used by the harness for the D2 check: the honest assignment must be accepted)."""
import json, os, subprocess
NAME = 'statement @ tag statement-v1 = 961cd6e: Holds.d1 = D1_DepositNote, Holds.d2 = D2_DepositComplete'
_HERE = os.path.dirname(os.path.abspath(__file__))
_cache = {}

def expected_output(inputs):
    key = tuple(inputs[k] for k in ('tokenId', 'value', 'noteAddressHash', 'depositSecret'))
    if key not in _cache:
        env = dict(os.environ, DEPS_DIR=os.path.abspath(_HERE + '/../match/work/deps') if 'DEPS_DIR' not in os.environ else os.environ['DEPS_DIR'])
        r = subprocess.run(['node', _HERE + '/match-statement-oracle-deposit.mjs'], input=json.dumps([{k: str(v) for k, v in zip(('tokenId', 'value', 'noteAddressHash', 'depositSecret'), key)}]),
                           capture_output=True, text=True, env=env, check=True)
        _cache[key] = int(json.loads(r.stdout)[0])
    return _cache[key]

def forbidden(inputs, output, deployed_output):
    return [] if output == expected_output(inputs) else ['D1: commitment != h2(pre, label) of the statement']
