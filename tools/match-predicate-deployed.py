"""Predicate for tools/match-lean-mutants-deposit.py: what is "forbidden" for a Deposit assignment, judged by the
DEPLOYED circuit (a pre-check only; the mutant results count only against the frozen statement).

forbidden(inputs, output, deployed_output) -> list of reasons (empty = not forbidden)
  inputs: dict name -> int (tokenId, value, context, noteAddressHash, depositSecret); output: the accepted outputCommitment;
  deployed_output: output of the deployed witness generator for the same inputs, or None if it refuses them.
To judge against the statement instead, write another module with the same function (for example one that calls an oracle
computed from the statement's definitions) and pass it as the harness's --predicate argument."""
NAME = 'deployed circuit (pre-check)'

def forbidden(inputs, output, deployed_output):
    r = []
    if inputs['value'] >= 2**128: r.append('value>=2^128')
    if inputs['tokenId'] >= 2**160: r.append('tokenId>=2^160')
    if deployed_output is not None and output != deployed_output: r.append('output differs from deployed')
    if deployed_output is None and not r: r.append('deployed refuses this input')
    return r
