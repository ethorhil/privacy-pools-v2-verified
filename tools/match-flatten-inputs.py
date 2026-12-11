#!/usr/bin/env python3
"""Flatten an input.json of a circuit into {"in": [...]} for tools/match-solve.py, in the order of the circuit's
input signals (the order of the copy's inputs, which the export keeps: public inputs and private inputs in declaration
order). usage: match-flatten-inputs.py <circuit> in.json out.json   circuit: ragequit | transact_NxM | deposit"""
import json, re, sys
c, src, dst = sys.argv[1:4]
d = json.load(open(src))
if c == 'deposit': keys = ['tokenId', 'value', 'context', 'noteAddressHash', 'depositSecret']
elif c == 'ragequit': keys = ['keystoreRoot', 'ownerAddress', 'value', 'tokenId', 'label', 'noteSecret', 'metadata', 'privateNullifyingKey',
                              'privateRevocableKey', 'keystoreLeafIndex', 'keystoreSiblings', 'keystoreTreeDepth']
elif c.startswith('transact_'):  # Transact.circom declaration order = PP.Transact.Inputs order
    keys = ['stateRoot', 'keystoreRoot', 'associationSetRoot', 'amountOut', 'tokenIdOut', 'context', 'ownerAddress', 'privateNullifyingKey',
            'privateRevocableKey', 'keystoreLeafIndex', 'keystoreSiblings', 'keystoreTreeDepth', 'noteSecret', 'value', 'label', 'tokenId',
            'stateLeafIndex', 'stateSiblings', 'stateTreeDepth', 'associationSetLeafIndex', 'associationSetSiblings', 'associationSetTreeDepth',
            'timestamp', 'outputNoteAddressHash', 'outputValue', 'outputLabel']
else: raise SystemExit('unknown circuit')
flat = []
def add(v):
    if isinstance(v, list):
        for x in v: add(x)
    else: flat.append(str(v))
for k in keys: add(d[k])
json.dump({'in': flat}, open(dst, 'w'))
print(len(flat), 'values')
