# Mirror map: Circom source line → Lean copy line

Sources: `upstream/privacy-pools-v2-monorepo/packages/circuits/circuits/` at commit
`1ee57b03a7a6a26a4bb70e9b3b49a4ca7fe2f6da` (tag `v1.0.2`):

- `templates/helpers/NoteCommitment.circom` (blob `094def1f9b`) → `PP/Circuit/NoteCommitment.lean`
- `templates/Deposit.circom` (blob `863ddff6f2`) → `PP/Circuit/Deposit.lean`
- `templates/helpers/KeystoreLeaf.circom` (blob `567aaa0748`) → `PP/Circuit/KeystoreLeaf.lean`
- `templates/helpers/ValueConservation.circom` (blob `c1e8b47625`) → `PP/Circuit/ValueConservation.lean`
- zk-kit `binary-merkle-root.circom` 2.0.0 (npm tarball, not in the monorepo tree) → `PP/Circuit/BinaryMerkleRoot.lean`
- circomlib 2.0.5 `LessThan`, `LessEqThan` → `PP/Circuit/Comparators.lean`
- `templates/Ragequit.circom` (blob `19f9a23bf6`) → `PP/Circuit/Ragequit.lean`
- `templates/Transact.circom` (blob `76907e64b5`) → `PP/Circuit/Transact.lean`
- `main/deposit.circom` (main component and public list) → not copied; see "Not in the copy".

One row per Circom line that declares or constrains something; comment and blank lines are left
out. "Differs" names every place where the copy is not a literal transcript, with the reason.
Spec, theorems and `circuit` wrappers in the Lean files have no Circom counterpart and are not
listed.

## Conventions used in every copy

| Circom | CLean copy | Why |
|---|---|---|
| `component X = T(...); X.in <== e;` | `let X ← T.circuit e` (the expression is the component input) | CLean's Circomlib copies do this (`Clean/Circomlib/Comparators.lean`, `IsEqual`). Circom `-O1` removes such signal-to-signal equalities too. |
| `out <== X.out;` or `s <== X.out;` (signal from a component output) | `let s := X` (no witness, no constraint); for an output signal, the returned expression is `X`'s output | Same convention. |
| `s <== e;` where `e` is an expression, e.g. `contextSquared <== context * context;` | `let _s <== e` | A new witness and its constraint, as in Circom. |
| `signal x;` (intermediate declaration) | no Lean line | Declaration only; the value is the `let`. |
| `signal input a; signal input b; ...` | `structure Inputs` with fields in declaration order | Input variables are laid out in field order. |
| `signal output a;` | single output: return type `Var field F`, no struct; several: `structure Outputs` | |
| constant component input (`inputs[3] <== 0`) | the literal `0` in the input vector | |
| `Poseidon(1)` | `Circomlib.Poseidon.circuit params_t2` on `#v[x]` | CLean removed its `Poseidon1` wrapper. |
| `Poseidon(2)`, `Poseidon(3)` | `Circomlib.Poseidon.Poseidon2.circuit`, `Poseidon3.circuit` | Aliases of the generic circuit at `params_t3`, `params_t4`. |
| `Poseidon(4)` | `Circomlib.Poseidon.Poseidon4.circuit` | Alias of the generic circuit at `params_t5`. |
| `Num2Bits(n)` | `Circomlib.Num2Bits.circuit n hn`, `hn : 2^n < BN254_PRIME` (lemmas `two_pow_128_lt`, `two_pow_160_lt` in `PP/Circuit/Field.lean`); output discarded with `let _name ←` | `hn` is Num2Bits's side condition in CLean. The source does not use the bits. |
| anonymous component `var v = X()(args);` or `signal s[n] <== X()(args);` | `let v ← X.circuit args`; the `var`/signal is the component's output | Same as the named-component convention. |
| `var` accumulator in a loop (`var root = 0; ... root += e;`) | carried in the fold state as an expression (`Circuit.foldlRange init step`); updates are `let root := root + e` | No witness, no constraint: a Circom `var` is compile-time. |
| `for (var i = a; i < n; i++)` | `Circuit.foldlRange`, `forEach` or `mapFinRange` over `Fin`; start at 1 is `foldlRange (n - 1)` with index `j.val + 1`; the counter used as a value is `.const (i.val : F)` | |
| `component c[n]` arrays, `c[i] = X(); c[i].in[k] <== e;` | the component is created in the loop body and its output is a local `let` | CLean has no array of component outputs; any later read of `c[i].out` is carried in the fold state or return value (see ValueConservation `matches`). |
| CLean `IsZero` inverse witness (e.g. ValueConservation `labelMatches[o][i]` via IsEqual) | `inv` is −1 times circom's `isz.inv`, because CLean's IsEqual feeds `in[0] - in[1]` where circom feeds `in[1] - in[0]` | Constraint-equivalent under that scaling (see `match/REPORT.md`). |

## NoteCommitment.circom → `PP/Circuit/NoteCommitment.lean`

| Circom line | Circom | Lean line | Lean | Differs |
|---|---|---|---|---|
| 19 | `template NoteCommitment() {` | 56 | `def main (input : Var Inputs F) : Circuit F (Var field F) := do` | |
| 22 | `signal input noteAddressHash;` | 49 | `noteAddressHash : F` | |
| 23 | `signal input tokenId;` | 50 | `tokenId : F` | |
| 24 | `signal input value;` | 51 | `value : F` | |
| 25 | `signal input metadata;` | 52 | `metadata : F` | |
| 26 | `signal input label;` | 53 | `label : F` | |
| 30 | `signal output commitment;` | 56 | return type `Var field F` | single output, no struct (convention) |
| 34 | `signal precommitment;` | none | | declaration only (convention) |
| 40 | `component precommitmentHasher = Poseidon(4);` | 58 | `let precommitmentHasher ← Circomlib.Poseidon.Poseidon4.circuit` | name is the component's output (convention) |
| 41 | `precommitmentHasher.inputs[0] <== noteAddressHash;` | 59 | `#v[input.noteAddressHash, ...]` | convention |
| 42 | `precommitmentHasher.inputs[1] <== tokenId;` | 59 | `#v[..., input.tokenId, ...]` | convention |
| 43 | `precommitmentHasher.inputs[2] <== value;` | 59 | `#v[..., input.value, ...]` | convention |
| 44 | `precommitmentHasher.inputs[3] <== metadata;` | 59 | `#v[..., input.metadata]` | convention |
| 45 | `precommitment <== precommitmentHasher.out;` | 60 | `let precommitment := precommitmentHasher` | no witness, no constraint (convention) |
| 49 | `component commitmentHasher = Poseidon(2);` | 62 | `let commitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit` | |
| 50 | `commitmentHasher.inputs[0] <== precommitment;` | 62 | `#v[precommitment, ...]` | convention |
| 51 | `commitmentHasher.inputs[1] <== label;` | 62 | `#v[..., input.label]` | convention |
| 52 | `commitment <== commitmentHasher.out;` | 63 | `return commitmentHasher` | output is the component output (convention) |

The template does no range checks (the header comment says the caller does them). The copy has none.

## Deposit.circom → `PP/Circuit/Deposit.lean`

The template does not include `NoteCommitment`; it hashes inline (precommitment, label and
commitment each by its own Poseidon), and the copy keeps that: `PP.Deposit.main` does not call
`PP.NoteCommitment.main`.

| Circom line | Circom | Lean line | Lean | Differs |
|---|---|---|---|---|
| 14 | `template Deposit() {` | 86 | `def main (input : Var Inputs F) : Circuit F (Var field F) := do` | |
| 18 | `signal input tokenId;` | 79 | `tokenId : F` | |
| 19 | `signal input value;` | 80 | `value : F` | |
| 20 | `signal input context;` | 81 | `context : F` | |
| 23 | `signal input noteAddressHash;` | 82 | `noteAddressHash : F` | |
| 24 | `signal input depositSecret;` | 83 | `depositSecret : F` | |
| 28 | `signal output outputCommitment;` | 86 | return type `Var field F` | single output, no struct (convention) |
| 32 | `signal precommitment;` | none | | declaration only (convention) |
| 33 | `signal label;` | none | | declaration only (convention) |
| 34 | `signal commitment;` | none | | declaration only (convention) |
| 39 | `component valueRangeCheck = Num2Bits(128);` | 88 | `let _valueRangeCheck ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.value` | `hn` argument; output discarded (convention) |
| 40 | `valueRangeCheck.in <== value;` | 88 | argument `input.value` | convention |
| 46 | `component tokenIdRangeCheck = Num2Bits(160);` | 90 | `let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId` | `hn` argument; output discarded (convention) |
| 47 | `tokenIdRangeCheck.in <== tokenId;` | 90 | argument `input.tokenId` | convention |
| 51 | `component precommitmentHasher = Poseidon(4);` | 92 | `let precommitmentHasher ← Circomlib.Poseidon.Poseidon4.circuit` | |
| 52 | `precommitmentHasher.inputs[0] <== noteAddressHash;` | 93 | `#v[input.noteAddressHash, ...]` | convention |
| 53 | `precommitmentHasher.inputs[1] <== tokenId;` | 93 | `#v[..., input.tokenId, ...]` | convention |
| 54 | `precommitmentHasher.inputs[2] <== value;` | 93 | `#v[..., input.value, ...]` | convention |
| 55 | `precommitmentHasher.inputs[3] <== 0;` | 93 | `#v[..., 0]` | constant input is the literal `0` (convention) |
| 56 | `precommitment <== precommitmentHasher.out;` | 94 | `let precommitment := precommitmentHasher` | no witness, no constraint (convention) |
| 59 | `component labelHasher = Poseidon(2);` | 96 | `let labelHasher ← Circomlib.Poseidon.Poseidon2.circuit` | |
| 60 | `labelHasher.inputs[0] <== precommitment;` | 96 | `#v[precommitment, ...]` | convention |
| 61 | `labelHasher.inputs[1] <== depositSecret;` | 96 | `#v[..., input.depositSecret]` | convention |
| 62 | `label <== labelHasher.out;` | 97 | `let label := labelHasher` | convention |
| 65 | `component commitmentHasher = Poseidon(2);` | 99 | `let commitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit` | |
| 66 | `commitmentHasher.inputs[0] <== precommitment;` | 99 | `#v[precommitment, ...]` | convention |
| 67 | `commitmentHasher.inputs[1] <== label;` | 99 | `#v[..., label]` | convention |
| 68 | `commitment <== commitmentHasher.out;` | 100 | `let commitment := commitmentHasher` | convention |
| 72 | `signal contextSquared;` | none | | declaration only (convention) |
| 73 | `contextSquared <== context * context;` | 102 | `let _contextSquared <== input.context * input.context` | new witness and its constraint, as in Circom; unused afterwards, as in the source |
| 76 | `outputCommitment <== commitment;` | 104 | `return commitment` | output is the expression `commitment` (convention) |

Order of the components is the Circom order (value check, tokenId check, precommitment, label,
commitment, `contextSquared`), so witnesses and constraints are emitted in that order.

## KeystoreLeaf.circom → `PP/Circuit/KeystoreLeaf.lean`

| Circom line | Circom | Lean line | Lean | Differs |
|---|---|---|---|---|
| 14 | `template KeystoreLeaf() {` | 48 | `def main (input : Var Inputs F) : Circuit F (Var field F) := do` | |
| 17 | `signal input ownerAddress;` | 43 | `ownerAddress : F` | |
| 18 | `signal input privateNullifyingKey;` | 44 | `privateNullifyingKey : F` | |
| 19 | `signal input authDigest;` | 45 | `authDigest : F` | |
| 23 | `signal output keystoreLeaf;` | 48 | return type `Var field F` | single output, no struct (convention) |
| 27 | `signal nullifyingKeyHash;` | none | | declaration only (convention) |
| 32 | `component nullifyingKeyHasher = Poseidon(1);` | 50 | `let nullifyingKeyHasher ← Circomlib.Poseidon.circuit params_t2 #v[...]` | `Poseidon(1)` convention |
| 33 | `nullifyingKeyHasher.inputs[0] <== privateNullifyingKey;` | 50 | `#v[input.privateNullifyingKey]` | convention |
| 34 | `nullifyingKeyHash <== nullifyingKeyHasher.out;` | 51 | `let nullifyingKeyHash := nullifyingKeyHasher` | no witness, no constraint (convention) |
| 37 | `component leafHasher = Poseidon(3);` | 53 | `let leafHasher ← Circomlib.Poseidon.Poseidon3.circuit` | |
| 38 | `leafHasher.inputs[0] <== ownerAddress;` | 54 | `#v[input.ownerAddress, ...]` | convention |
| 39 | `leafHasher.inputs[1] <== nullifyingKeyHash;` | 54 | `#v[..., nullifyingKeyHash, ...]` | convention |
| 40 | `leafHasher.inputs[2] <== authDigest;` | 54 | `#v[..., input.authDigest]` | convention |
| 41 | `keystoreLeaf <== leafHasher.out;` | 55 | `return leafHasher` | output is the component output (convention) |

## binary-merkle-root.circom (zk-kit 2.0.0) → `PP/Circuit/BinaryMerkleRoot.lean`

Source: npm `@zk-kit/binary-merkle-root.circom` 2.0.0, `src/binary-merkle-root.circom` (the
monorepo pins it in `pnpm-lock.yaml`). It is not part of the monorepo's own circuit files.
Includes `poseidon.circom`, `mux1.circom`, `comparators.circom` (circomlib); `Num2Bits` comes
in through them.

The `for` loop is `Circuit.foldlRange MAX_DEPTH`; `level` is its body. The fold state is
`(nodes[i], root)`: `nodes[i]` and the Circom `var root` (the expression `roots[0] + ... +
roots[i-1]`) are carried as expressions.

| Circom line | Circom | Lean line | Lean | Differs |
|---|---|---|---|---|
| 23 | `template BinaryMerkleRoot(MAX_DEPTH) {` | 80 | `def main (MAX_DEPTH) (hn) (input : Var (Inputs MAX_DEPTH) F) : Circuit F (Expression F) := do` | template parameter is an explicit argument; `hn` is Num2Bits's side condition (convention) |
| 24 | `signal input leaf, depth, index, siblings[MAX_DEPTH];` | 60-63 | `leaf : F`, `depth : F`, `index : F`, `siblings : Vector F MAX_DEPTH` (`structure Inputs`, line 59) | |
| 26 | `signal output out;` | 80 | return type `Expression F` | single output, no struct (convention) |
| 28 | `signal nodes[MAX_DEPTH + 1];` | none | | declaration only (convention); `nodes[i]` is the fold state's first component |
| 29 | `nodes[0] <== leaf;` | 83 | initial state `(input.leaf, 0)`, first component | signal alias, no witness (convention) |
| 31 | `signal roots[MAX_DEPTH];` | none | | declaration only (convention) |
| 32 | `var root = 0;` | 83 | initial state `(input.leaf, 0)`, second component | `var` carried in the fold state as an expression (convention); starts as the literal `0` |
| 34 | `signal indices[MAX_DEPTH] <== Num2Bits(MAX_DEPTH)(index);` | 82 | `let indices ← Circomlib.Num2Bits.circuit MAX_DEPTH hn input.index` | anonymous component `X()(args)` and signal array from its output: `indices` is the output vector, no witness of its own (convention); `hn` argument |
| 36 | `for (var i = 0; i < MAX_DEPTH; i++) {` | 83-84, 68-70 | `Circuit.foldlRange MAX_DEPTH (input.leaf, 0) (level input.depth input.siblings indices)`; `level ... (i : Fin MAX_DEPTH)` | loop as fold (convention); the `⟨501, ...⟩` argument (lines 85-89) is the constant local length of one iteration, no Circom counterpart |
| 37 | `var isDepth = IsEqual()([depth, i]);` | 72 | `let isDepth ← Circomlib.IsEqual.circuit (depth, .const (i.val : F))` | anonymous component; the `var` is the component's output expression; array literal `[depth, i]` is the pair; the loop counter `i` is the field constant `.const (i.val : F)` (a compile-time constant in Circom too) |
| 39 | `roots[i] <== isDepth * nodes[i];` | 73 | `let roots_i <== isDepth * node` | new witness and its constraint, as in Circom |
| 41 | `root += roots[i];` | 74 | `let root := root + roots_i` | `var` update is an expression, no witness (convention) |
| 43 | `var c[2][2] = [ [nodes[i], siblings[i]], [siblings[i], nodes[i]] ];` | 76 | `c := #v[(node, siblings[i]), (siblings[i], node)]` | the `var` array is the `c` field of MultiMux1's input, as a vector of pairs (`c[j][0], c[j][1]`); no witness |
| 44 | `var childNodes[2] = MultiMux1(2)(c, indices[i]);` | 75-76 | `let childNodes ← Circomlib.MultiMux1.circuit 2 { c := ..., s := indices[i] }` | anonymous component; `s := indices[i]`; `childNodes` is the vector of the two outputs |
| 46 | `nodes[i + 1] <== Poseidon(2)(childNodes);` | 77-78 | `let next ← Circomlib.Poseidon.Poseidon2.circuit childNodes`; `return (next, root)` | anonymous component; `nodes[i+1]` is the component's output, signal alias, no witness (convention) |
| 49 | `var isDepth = IsEqual()([depth, MAX_DEPTH]);` | 90 | `let isDepth ← Circomlib.IsEqual.circuit (input.depth, .const (MAX_DEPTH : F))` | anonymous component; this `var isDepth` is a second declaration after the loop, shadowing the loop-local one; the literal `MAX_DEPTH` is `.const (MAX_DEPTH : F)` |
| 51 | `out <== root + isDepth * nodes[MAX_DEPTH];` | 91-92 | `let out <== root + isDepth * nodeLast`; `return out` | new witness and its constraint (`out` is a product expression, not an alias); `nodes[MAX_DEPTH]` is `nodeLast`, the fold's final first component |

## ValueConservation.circom → `PP/Circuit/ValueConservation.lean`

Loops are `Circuit.forEach`, `Circuit.foldlRange` and `Circuit.mapFinRange` (convention). The
template has no output signals: `main` returns `Var unit F`.

| Circom line | Circom | Lean line | Lean | Differs |
|---|---|---|---|---|
| 22 | `template ValueConservation(nInputs, mOutputs) {` | 194 | `def main (input : Var (Inputs nInputs mOutputs) F) : Circuit F (Var unit F) := do` | template parameters are implicit arguments, with `[NeZero nInputs] [NeZero mOutputs]` (the header says both are `>= 1`; `inputValues[0]` is read) |
| 26 | `signal input inputValues[nInputs];` | 111 | `inputValues : Vector F nInputs` | |
| 27 | `signal input inputLabels[nInputs];` | 112 | `inputLabels : Vector F nInputs` | |
| 28 | `signal input outputValues[mOutputs];` | 113 | `outputValues : Vector F mOutputs` | |
| 29 | `signal input outputLabels[mOutputs];` | 114 | `outputLabels : Vector F mOutputs` | |
| 30 | `signal input amountOut;` | 115 | `amountOut : F` | |
| 35-38 | `signal inputSum[nInputs]; outputSum[mOutputs]; totalIn; totalOut;` | none | | declarations only (convention) |
| 41-42 | `signal inputAccum[...]; signal outputAccum[...];` | none | | declarations only (convention); `inputAccum[o][k]` and `outputAccum[o][k]` are the fold states |
| 46-52 | `component ...[...];` (seven component arrays) | none | | declarations only |
| 65 | `for (var i = 0; i < nInputs; i++) {` | 196 | `Circuit.forEach input.inputValues rangeCheck rangeCheck_constantLength` | loop as `forEach` over the vector; `rangeCheck` (line 121) is the body of all three range-check blocks |
| 66 | `inputValueRangeChecks[i] = Num2Bits(128);` | 122 | `let _ ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt v` | `hn` argument; output discarded (convention); `rangeCheck_constantLength` (line 127) is a length lemma, no Circom counterpart |
| 67 | `inputValueRangeChecks[i].in <== inputValues[i];` | 196 | element `inputValues[i]` is the argument `v` | convention |
| 69 | `for (var o = 0; o < mOutputs; o++) {` | 197 | `Circuit.forEach input.outputValues rangeCheck rangeCheck_constantLength` | as line 65 |
| 70 | `outputValueRangeChecks[o] = Num2Bits(128);` | 122 | as line 66 | |
| 71 | `outputValueRangeChecks[o].in <== outputValues[o];` | 197 | element `outputValues[o]` | convention |
| 73 | `amountOutRangeCheck = Num2Bits(128);` | 198, 122 | `rangeCheck input.amountOut` | as line 66 |
| 74 | `amountOutRangeCheck.in <== amountOut;` | 198 | argument `input.amountOut` | convention |
| 79 | `inputSum[0] <== inputValues[0];` | 200 | initial state `input.inputValues[0]'(...)` | signal alias, no witness (convention); the proof term is `NeZero` |
| 80 | `for (var i = 1; i < nInputs; i++) {` | 200-201, 133 | `Circuit.foldlRange (nInputs - 1) ... (sumStep input.inputValues ...)` | loop starting at 1 is `foldlRange (nInputs - 1)` with index `j.val + 1` for `j : Fin (k - 1)` (line 135) |
| 81 | `inputSum[i] <== inputSum[i-1] + inputValues[i];` | 135 | `let next <== prev + values[j.val + 1]'(by omega)` | new witness and its constraint, as in Circom; `prev` is `inputSum[i-1]`; the bound proof `by omega` has no counterpart |
| 83 | `totalIn <== inputSum[nInputs - 1];` | 200 | `let totalIn ← Circuit.foldlRange ...` | signal alias: `totalIn` is the fold's final state (for `nInputs = 1` the initial state) |
| 86 | `outputSum[0] <== outputValues[0];` | 202 | initial state `input.outputValues[0]'(...)` | as line 79 |
| 87 | `for (var i = 1; i < mOutputs; i++) {` | 202-203, 133 | `Circuit.foldlRange (mOutputs - 1) ... (sumStep input.outputValues ...)` | as line 80 |
| 88 | `outputSum[i] <== outputSum[i-1] + outputValues[i];` | 135 | same `sumStep` | as line 81 |
| 91 | `totalOut <== outputSum[mOutputs - 1] + amountOut;` | 204 | `let totalOut <== outputSumLast + input.amountOut` | new witness and its constraint; `outputSumLast` is `outputSum[mOutputs - 1]` |
| 94 | `totalIn === totalOut;` | 205 | `totalIn === totalOut` | |
| 101 | `for (var outIdx = 0; outIdx < mOutputs; outIdx++) {` | 207, 168 | `Circuit.mapFinRange mOutputs (perLabel input)`; body `perLabel input outIdx` | loop as `mapFinRange`; the body returns `matchSum` (see line 153); the `⟨..., perLabel_localLength ...⟩` argument (line 208) is a length proof, no counterpart |
| 103 | `inputAccum[outIdx][0] <== 0;` | 170 | `let inputAccum0 <== (0 : Expression F)` | new witness and its constraint (`<== expression` convention, including a constant) |
| 106 | `for (var inIdx = 0; inIdx < nInputs; inIdx++) {` | 171, 139-142 | `Circuit.foldlRange nInputs (inputAccum0, 0) (inputStep input outIdx)` | loop as fold; the state is `(inputAccum[outIdx][inIdx], matchSum)`; the second component starts at the literal `0` |
| 108 | `labelMatches[outIdx][inIdx] = IsEqual();` | 143 | `let labelMatch ← Circomlib.IsEqual.circuit (input.inputLabels[inIdx], input.outputLabels[outIdx])` | component output is `labelMatch` (convention) |
| 109 | `labelMatches[outIdx][inIdx].in[0] <== inputLabels[inIdx];` | 143 | first component of the pair | convention |
| 110 | `labelMatches[outIdx][inIdx].in[1] <== outputLabels[outIdx];` | 143 | second component of the pair | convention |
| 115-116 | `inputAccum[outIdx][inIdx + 1] <== inputAccum[outIdx][inIdx] + inputValues[inIdx] * labelMatches[outIdx][inIdx].out;` | 144 | `let next <== acc + input.inputValues[inIdx] * labelMatch` | new witness and its constraint, as in Circom |
| 120 | `outputAccum[outIdx][0] <== 0;` | 172 | `let outputAccum0 <== (0 : Expression F)` | as line 103 |
| 123 | `for (var otherOutIdx = 0; otherOutIdx < mOutputs; otherOutIdx++) {` | 173, 148-149 | `Circuit.foldlRange mOutputs outputAccum0 (outputStep input outIdx)` | loop as fold; the state is `outputAccum[outIdx][otherOutIdx]` |
| 125 | `outputLabelMatches[outIdx][otherOutIdx] = IsEqual();` | 150 | `let outputLabelMatch ← Circomlib.IsEqual.circuit (...)` | as line 108 |
| 126 | `outputLabelMatches[outIdx][otherOutIdx].in[0] <== outputLabels[otherOutIdx];` | 151 | first component `input.outputLabels[otherOutIdx]` | convention |
| 127 | `outputLabelMatches[outIdx][otherOutIdx].in[1] <== outputLabels[outIdx];` | 151 | second component `input.outputLabels[outIdx]` | convention |
| 131-132 | `outputAccum[outIdx][otherOutIdx + 1] <== outputAccum[outIdx][otherOutIdx] + outputValues[otherOutIdx] * outputLabelMatches[outIdx][otherOutIdx].out;` | 152 | `let next <== acc + input.outputValues[otherOutIdx] * outputLabelMatch` | new witness and its constraint |
| 137 | `conservationChecks[outIdx] = LessEqThan(128);` | 174 | `let conservationCheck ← PP.Comparators.LessEqThan.circuit 128 two_pow_129_lt (...)` | `PP.Comparators.LessEqThan.circuit`, not CLean's `Circomlib.LessEqThan.circuit`: same constraints, assumption-free description; see "Comparators". `two_pow_129_lt` (line 107) is `hn` (`2^(128+1) < BN254_PRIME`) |
| 138 | `conservationChecks[outIdx].in[0] <== outputAccum[outIdx][mOutputs];` | 175 | first component `outputAccumLast` | convention |
| 139 | `conservationChecks[outIdx].in[1] <== inputAccum[outIdx][nInputs];` | 175 | second component `inputAccumLast` | convention |
| 141 | `conservationChecks[outIdx].out === 1;` | 176 | `conservationCheck === 1` | |
| 152 | `for (var o = 0; o < mOutputs; o++) {` | 210, 190 | `Circuit.forEach matchSumPerOutput inherited` | loop as `forEach` over the vector returned by line 207 |
| 153 | `var matches = 0;` | 171 | initial state `(inputAccum0, 0)`, second component | `matches` (a Lean keyword) is `matchSum`, and it is built in the state of the inner `inIdx` loop (line 145) rather than in the second loop over `o`. Same expression `labelMatches[o][0].out + ... + labelMatches[o][nInputs-1].out`; no witness or constraint differs |
| 155 | `matches += labelMatches[o][i].out;` | 145 | `return (next, matchSum + labelMatch)` | as line 153 |
| 157 | `labelInherited[o] = IsZero();` | 191 | `let labelInherited ← Circomlib.IsZero.circuit matchSum` | component output is `labelInherited` (convention) |
| 158 | `labelInherited[o].in <== matches;` | 191 | argument `matchSum` | convention |
| 159 | `labelInherited[o].out === 0;` | 192 | `labelInherited === 0` | |

Order of witnesses and constraints: range checks (inputs, outputs, `amountOut`), the two sum
chains, `totalOut`, `totalIn === totalOut`, then per output `outIdx` the input accumulator, the
output accumulator, the comparator and `=== 1`, then the inheritance checks, as in Circom.

## Comparators: circomlib 2.0.5 `LessThan`, `LessEqThan` → `PP/Circuit/Comparators.lean`

The circomlib text is quoted in the header of `PP/Circuit/Comparators.lean` (lines 18-41).

| Circom line (circomlib 2.0.5) | Circom | Lean line | Lean | Differs |
|---|---|---|---|---|
| `template LessThan(n)` | `template LessThan(n) {` | 67-68 | `def LessThan.circuit (n) (hn : 2^(n+1) < p) ... main := Circomlib.LessThan.main n hn` | `main` is CLean's `Circomlib.LessThan.main`, not a new copy; only the description (`Spec`, `ProverAssumptions`) is new |
| | `signal input in[2];` | 67 | `fieldPair` input | |
| | `signal output out;` | 67 | `field` output | |
| | `component n2b = Num2Bits(n+1);` | 68 | inside `Circomlib.LessThan.main` | `hn : 2^(n+1) < p` is Num2Bits's side condition |
| | `n2b.in <== in[0]+ (1 << n) - in[1];` | 68 | inside `Circomlib.LessThan.main` | convention |
| | `out <== 1-n2b.out[n];` | 68 | inside `Circomlib.LessThan.main` | |
| `template LessEqThan(n)` | `template LessEqThan(n) {` | 97-98 | `def LessEqThan.circuit (n) (hn) ... main := fun (x, y) => LessThan.circuit n hn (x, y + 1)` | |
| | `component lt = LessThan(n);` | 98 | `LessThan.circuit n hn (...)` | the PP `LessThan.circuit`, whose `main` is the CLean one |
| | `lt.in[0] <== in[0];` | 98 | first component `x` | convention |
| | `lt.in[1] <== in[1]+1;` | 98 | second component `y + 1` | convention (the expression is the component input) |
| | `lt.out ==> out;` | 98 | the result of `LessThan.circuit` is the output | alias, no witness (convention) |

Why a separate description. CLean's `Circomlib.LessEqThan.circuit n` has the assumption that
both inputs are `< 2^n` and promises nothing otherwise. `ValueConservation` compares per-label
sums with `LessEqThan(128)`; a sum of several values `< 2^128` can reach `2^128` or more, so
the assumption cannot be discharged. The constraints are identical; only the description
differs. `Num2Bits(n+1)` of `d = in0 + 2^n - in1` forces `d.val < 2^(n+1)` (the bit
decomposition has `n+1` bits and `2^(n+1) < p`, so the equation holds over the integers). Bit
`n` of such a `d` is 1 exactly when `d.val >= 2^n`, so `out = 1 - bit n` is 1 exactly when
`d.val < 2^n`. Hence `LessThan.Spec` (lines 60-62) needs no assumption: the constraint on
`d.val` is part of the `Spec`, and `ProverAssumptions` (line 64) is the same bound, which an
honest prover must satisfy to produce the witness.

## Ragequit.circom → `PP/Circuit/Ragequit.lean`

Blob `19f9a23bf6`. The Lean has `Inputs` (line 100), `Outputs` (115) and `main` (120). Circom
lines 1-20 (pragma, includes, header comment), 22, 23, 30, 31, 35, 36, 40, 48-54, 58-64, 73, 78,
84, 94-97, 102-106, 114, 117-118, 124-125 are comments, blank lines or `include`s: declarations
only, no Lean line. The template is generic in `maxDepth`; the deployed instance is
`main/ragequit.circom` line 6, `component main {public[keystoreRoot, ownerAddress, value, tokenId,
label]} = Ragequit(18);`, which is not copied (the public list is not in the Lean). The depth 18
instance and the snarkjs export are in `PP/Export/RagequitOps.lean` (`def depth : ℕ := 18`, line
28), which calls `PP.Ragequit.main 18` and lays the inputs out in `Inputs` field order; the
backend makes every input public.

| Circom line | Circom | Lean line | Lean | Differs |
|---|---|---|---|---|
| 21 | `template Ragequit(maxDepth) {` | 120-121 | `def main (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) (input : Var (Inputs maxDepth) F) : Circuit F (Var Outputs F) := do` | template parameter is an explicit argument; `hn` is `BinaryMerkleRoot`'s Num2Bits side condition (convention) |
| 24 | `signal input keystoreRoot;` | 101 | `keystoreRoot : F` | |
| 25 | `signal input ownerAddress;` | 102 | `ownerAddress : F` | |
| 26 | `signal input value;` | 103 | `value : F` | |
| 27 | `signal input tokenId;` | 104 | `tokenId : F` | |
| 28 | `signal input label;` | 105 | `label : F` | |
| 32 | `signal output nullifierHash;` | 116, 149 | `nullifierHash : F` in `structure Outputs`; `return { nullifierHash := nullifierHasher, ... }` | two outputs: struct (convention). Outputs are declared between the public and private inputs in Circom; `Inputs` leaves them out, so the input order is unchanged |
| 33 | `signal output commitment;` | 117, 149 | `commitment : F` in `structure Outputs`; `commitment := commitment` | same |
| 37 | `signal input noteSecret;` | 106 | `noteSecret : F` | |
| 38 | `signal input metadata;` | 107 | `metadata : F` | |
| 42 | `signal input privateNullifyingKey;` | 108 | `privateNullifyingKey : F` | |
| 43 | `signal input privateRevocableKey;` | 109 | `privateRevocableKey : F` | |
| 44 | `signal input keystoreLeafIndex;` | 110 | `keystoreLeafIndex : F` | |
| 45 | `signal input keystoreSiblings[maxDepth];` | 111 | `keystoreSiblings : Vector F maxDepth` | |
| 46 | `signal input keystoreTreeDepth;` | 112 | `keystoreTreeDepth : F` | |
| 55 | `component tokenIdRangeCheck = Num2Bits(160);` | 123 | `let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId` | `hn` argument; output discarded (convention) |
| 56 | `tokenIdRangeCheck.in <== tokenId;` | 123 | argument `input.tokenId` | convention |
| 65 | `component keystoreDepthRange = Num2Bits(6);` | 125 | `let _keystoreDepthRange ← Circomlib.Num2Bits.circuit 6 two_pow_6_lt input.keystoreTreeDepth` | `hn` is `two_pow_6_lt`, proved in this file (line 97); output discarded (convention) |
| 66 | `keystoreDepthRange.in <== keystoreTreeDepth;` | 125 | argument `input.keystoreTreeDepth` | convention |
| 68 | `component keystoreDepthCheck = LessEqThan(6);` | 126-127 | `let keystoreDepthCheck ← Circomlib.LessEqThan.circuit 6 two_pow_7_lt (input.keystoreTreeDepth, .const (maxDepth : F))` | `two_pow_7_lt` (line 94) is the side condition of CLean's `LessEqThan`; the output is the component output (convention) |
| 69 | `keystoreDepthCheck.in[0] <== keystoreTreeDepth;` | 127 | first component of the pair `input.keystoreTreeDepth` | convention; `in[0..1]` is the pair |
| 70 | `keystoreDepthCheck.in[1] <== maxDepth;` | 127 | second component `.const (maxDepth : F)` | the template parameter is a compile-time constant in Circom; here the cast of the Lean `ℕ` into `F` as a constant expression |
| 71 | `keystoreDepthCheck.out === 1;` | 128 | `keystoreDepthCheck === 1` | |
| 74 | `component authDigestHasher = Poseidon(2);` | 130 | `let authDigestHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[0, input.privateRevocableKey]` | |
| 75 | `authDigestHasher.inputs[0] <== 0;` | 130 | `#v[0, ...]` | constant input is the literal `0` (convention) |
| 76 | `authDigestHasher.inputs[1] <== privateRevocableKey;` | 130 | `#v[..., input.privateRevocableKey]` | convention |
| 79 | `component keyLeaf = KeystoreLeaf();` | 132 | `let keyLeaf ← PP.KeystoreLeaf.circuit` | the output `keyLeaf.keystoreLeaf` is `keyLeaf` (convention) |
| 80 | `keyLeaf.ownerAddress <== ownerAddress;` | 133 | `ownerAddress := input.ownerAddress` | struct field of the component input (convention) |
| 81 | `keyLeaf.privateNullifyingKey <== privateNullifyingKey;` | 133 | `privateNullifyingKey := input.privateNullifyingKey` | convention |
| 82 | `keyLeaf.authDigest <== authDigestHasher.out;` | 134 | `authDigest := authDigestHasher` | convention |
| 85 | `component authorizationProof = BinaryMerkleRoot(maxDepth);` | 136 | `let authorizationProof ← PP.BinaryMerkleRoot.circuit maxDepth hn` | template parameter and `hn` as arguments |
| 86 | `authorizationProof.leaf <== keyLeaf.keystoreLeaf;` | 137 | `leaf := keyLeaf` | convention |
| 87 | `authorizationProof.index <== keystoreLeafIndex;` | 137 | `index := input.keystoreLeafIndex` | convention; the Lean struct lists `depth` before `index`, the Circom assigns `index` first; no effect on constraints |
| 88 | `authorizationProof.depth <== keystoreTreeDepth;` | 137 | `depth := input.keystoreTreeDepth` | convention |
| 89 | `for (var i = 0; i < maxDepth; i++) {` | 138 | none (folded into the next row) | the loop only wires an array |
| 90 | `authorizationProof.siblings[i] <== keystoreSiblings[i];` | 138 | `siblings := input.keystoreSiblings` | array wiring: the whole vector is the struct field |
| 92 | `authorizationProof.out === keystoreRoot;` | 139 | `authorizationProof === input.keystoreRoot` | |
| 98 | `component noteAddrHasher = Poseidon(2);` | 141 | `let noteAddrHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[input.ownerAddress, input.noteSecret]` | |
| 99 | `noteAddrHasher.inputs[0] <== ownerAddress;` | 141 | `#v[input.ownerAddress, ...]` | convention |
| 100 | `noteAddrHasher.inputs[1] <== noteSecret;` | 141 | `#v[..., input.noteSecret]` | convention |
| 107 | `component noteCommitment = NoteCommitment();` | 142 | `let noteCommitment ← PP.NoteCommitment.circuit` | |
| 108 | `noteCommitment.noteAddressHash <== noteAddrHasher.out;` | 143 | `noteAddressHash := noteAddrHasher` | convention |
| 109 | `noteCommitment.tokenId <== tokenId;` | 143 | `tokenId := input.tokenId` | convention |
| 110 | `noteCommitment.value <== value;` | 143 | `value := input.value` | convention |
| 111 | `noteCommitment.metadata <== metadata;` | 144 | `metadata := input.metadata` | convention |
| 112 | `noteCommitment.label <== label;` | 144 | `label := input.label` | convention |
| 115 | `commitment <== noteCommitment.commitment;` | 145, 149 | `let commitment := noteCommitment`; `commitment := commitment` in the returned struct | signal from a component output: no witness, no constraint (convention) |
| 120 | `component nullifierHasher = Poseidon(2);` | 147 | `let nullifierHasher ← Circomlib.Poseidon.Poseidon2.circuit` | |
| 121 | `nullifierHasher.inputs[0] <== privateNullifyingKey;` | 148 | `#v[input.privateNullifyingKey, ...]` | convention |
| 122 | `nullifierHasher.inputs[1] <== noteCommitment.commitment;` | 148 | `#v[..., noteCommitment]` | convention |
| 123 | `nullifierHash <== nullifierHasher.out;` | 149 | `nullifierHash := nullifierHasher` in the returned struct | output is the component output (convention) |

Order check: the Lean emits the components in the Circom order (tokenId check, depth range,
depth check and its `=== 1`, authDigest hasher, keyLeaf, authorizationProof and its `===`,
noteAddrHasher, noteCommitment, nullifierHasher). No order difference. The template does no range
check on `value` (comment at lines 103-106); the copy has none.

## Transact.circom → `PP/Circuit/Transact.lean`

Blob `76907e64b5`, 286 lines. **Note:** this section was written against an earlier revision of
`PP/Circuit/Transact.lean`, before `PP.ValueConservation.circuit` was finished. The Circom lines
and the correspondence are as written; Lean line numbers from `outputNote` on are shifted in the
final file. The final file has `COMMITMENT_LEAF_TAG` (34), `Inputs` (43), `Outputs` (77),
`inputNote` (86), `outputNote` (157) and `main` (172). Circom lines 1-28 (pragma, includes, header comment), 30-35,
38, 47, 52, 61, 75, 81-86, 93-96, 101, 107, 117-124, 134-143, 156, 173, 177, 182, 191-192, 198, 208,
211, 216, 226-229, 236-238, 243, 247, 257-258, 267, 271-275, 278-283 are comments or blank lines,
and lines 136-139, 144-153, 239-240 are pure `component X[n];` or `signal x[n];` array declarations
(`stateDepthRange`, `stateDepthCheck`, `associationSetDepthRange`, `associationSetDepthCheck`,
`inputCommitments`, `labelHashes`, `valueRangeChecks`, `noteAddrHashers`, `inputNoteCommitments`,
`inputMerkleProofs`, `labelHashers`, `associationSetProofs`, `nullifierHashers`,
`timestampedLeafHashers`, `outputValueRangeChecks`, `outputNoteCommitments`), and line 284
(`signal contextSquared;`): declarations only, no Lean line. Deployed as `Transact(N, M, 22, 18,
18)` with the public list in `main/transact*` (not copied).

Differences that hold throughout, in addition to the conventions table:

- The per-input loop (Circom 155-234) is `Circuit.mapFinRange nInputs (inputNote hS hA input)`
  (Lean 163); `inputNote` returns `nullifierHashes[i]`. The per-output loop (242-255) is
  `Circuit.mapFinRange mOutputs (outputNote input)` (165); `outputNote` returns
  `outputCommitments[j]`. Both loops emit their components per index in Circom order.
- 2-D signal arrays `stateSiblings[nInputs][stateMaxDepth]` and
  `associationSetSiblings[nInputs][associationSetMaxDepth]` are
  `ProvableVector (fields stateMaxDepth) nInputs F` (Lean 65) and
  `ProvableVector (fields associationSetMaxDepth) nInputs F` (68). The inner `for (var j ...)`
  sibling copy is the whole row `input.stateSiblings[i]`.
- `var COMMITMENT_LEAF_TAG` is the Lean `def COMMITMENT_LEAF_TAG : F` (34-35), used as
  `.const COMMITMENT_LEAF_TAG` (112).
- `metadata <== 0` is the literal `0` in the `NoteCommitment` input struct.
- `conservation.inputValues <== value` and the other array wirings are struct fields
  (`inputValues := input.value`, ...).
- `in[1] <== stateMaxDepth` (and the other two depths) is `.const (stateMaxDepth : F)`: a template
  parameter, a compile-time constant in Circom; here the cast of the Lean `ℕ`.
- Extra proof parameters, no Circom counterpart: `hsize : nInputs + mOutputs < 2^64`
  (ValueConservation's condition), `hS`, `hK`, `hA` (`2^depth < BN254_PRIME`, the side condition
  of `BinaryMerkleRoot` for the state, keystore and association-set depths), `[NeZero nInputs]`
  `[NeZero mOutputs]` (ValueConservation's). The template parameters are implicit (`variable`
  at Lean line 82).

| Circom line | Circom | Lean line | Lean | Differs |
|---|---|---|---|---|
| 29 | `template Transact(nInputs, mOutputs, stateMaxDepth, keystoreMaxDepth, associationSetMaxDepth) {` | 140-144 | `def main [NeZero nInputs] [NeZero mOutputs] (hsize) (hS) (hK) (hA) (input : Var (Inputs ...) F) : Circuit F (Var (Outputs nInputs mOutputs) F) := do` | template parameters implicit; extra proof parameters (above) |
| 36 | `var COMMITMENT_LEAF_TAG = 3791694...485913;` | 34-35 | `def COMMITMENT_LEAF_TAG : F := 3791694...485913` | `var` is a Lean `def`, same number |
| 40 | `signal input stateRoot;` | 46 | `stateRoot : F` | |
| 41 | `signal input keystoreRoot;` | 47 | `keystoreRoot : F` | |
| 42 | `signal input associationSetRoot;` | 48 | `associationSetRoot : F` | |
| 43 | `signal input amountOut;` | 49 | `amountOut : F` | |
| 44 | `signal input tokenIdOut;` | 50 | `tokenIdOut : F` | |
| 45 | `signal input context;` | 51 | `context : F` | |
| 49 | `signal output nullifierHashes[nInputs];` | 78 | `nullifierHashes : Vector F nInputs` in `structure Outputs` | two outputs: struct (convention); outputs are left out of `Inputs`, so input order is unchanged |
| 50 | `signal output outputCommitments[mOutputs];` | 79 | `outputCommitments : Vector F mOutputs` | same |
| 54 | `signal input ownerAddress;` | 53 | `ownerAddress : F` | |
| 55 | `signal input privateNullifyingKey;` | 54 | `privateNullifyingKey : F` | |
| 56 | `signal input privateRevocableKey;` | 55 | `privateRevocableKey : F` | |
| 57 | `signal input keystoreLeafIndex;` | 56 | `keystoreLeafIndex : F` | |
| 58 | `signal input keystoreSiblings[keystoreMaxDepth];` | 57 | `keystoreSiblings : Vector F keystoreMaxDepth` | |
| 59 | `signal input keystoreTreeDepth;` | 58 | `keystoreTreeDepth : F` | |
| 63 | `signal input noteSecret[nInputs];` | 60 | `noteSecret : Vector F nInputs` | |
| 64 | `signal input value[nInputs];` | 61 | `value : Vector F nInputs` | |
| 65 | `signal input label[nInputs];` | 62 | `label : Vector F nInputs` | |
| 66 | `signal input tokenId;` | 63 | `tokenId : F` | |
| 67 | `signal input stateLeafIndex[nInputs];` | 64 | `stateLeafIndex : Vector F nInputs` | |
| 68 | `signal input stateSiblings[nInputs][stateMaxDepth];` | 65 | `stateSiblings : ProvableVector (fields stateMaxDepth) nInputs F` | 2-D array |
| 69 | `signal input stateTreeDepth[nInputs];` | 66 | `stateTreeDepth : Vector F nInputs` | |
| 70 | `signal input associationSetLeafIndex[nInputs];` | 67 | `associationSetLeafIndex : Vector F nInputs` | |
| 71 | `signal input associationSetSiblings[nInputs][associationSetMaxDepth];` | 68 | `associationSetSiblings : ProvableVector (fields associationSetMaxDepth) nInputs F` | 2-D array |
| 72 | `signal input associationSetTreeDepth[nInputs];` | 69 | `associationSetTreeDepth : Vector F nInputs` | |
| 73 | `signal input timestamp[nInputs];` | 70 | `timestamp : Vector F nInputs` | |
| 77 | `signal input outputNoteAddressHash[mOutputs];` | 72 | `outputNoteAddressHash : Vector F mOutputs` | |
| 78 | `signal input outputValue[mOutputs];` | 73 | `outputValue : Vector F mOutputs` | |
| 79 | `signal input outputLabel[mOutputs];` | 74 | `outputLabel : Vector F mOutputs` | |
| 87 | `component tokenIdRangeCheck = Num2Bits(160);` | 146 | `let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId` | `hn` argument; output discarded (convention) |
| 88 | `tokenIdRangeCheck.in <== tokenId;` | 146 | argument `input.tokenId` | convention |
| 90 | `component tokenIdOutRangeCheck = Num2Bits(160);` | 147 | `let _tokenIdOutRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenIdOut` | same |
| 91 | `tokenIdOutRangeCheck.in <== tokenIdOut;` | 147 | argument `input.tokenIdOut` | convention |
| 97 | `component authDigestHasher = Poseidon(2);` | 149 | `let authDigestHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[0, input.privateRevocableKey]` | |
| 98 | `authDigestHasher.inputs[0] <== 0;` | 149 | `#v[0, ...]` | literal `0` (convention) |
| 99 | `authDigestHasher.inputs[1] <== privateRevocableKey;` | 149 | `#v[..., input.privateRevocableKey]` | convention |
| 102 | `component keyLeaf = KeystoreLeaf();` | 150 | `let keyLeaf ← PP.KeystoreLeaf.circuit` | output is the component output (convention) |
| 103 | `keyLeaf.ownerAddress <== ownerAddress;` | 151 | `ownerAddress := input.ownerAddress` | convention |
| 104 | `keyLeaf.privateNullifyingKey <== privateNullifyingKey;` | 151 | `privateNullifyingKey := input.privateNullifyingKey` | convention |
| 105 | `keyLeaf.authDigest <== authDigestHasher.out;` | 152 | `authDigest := authDigestHasher` | convention |
| 108 | `component authorizationProof = BinaryMerkleRoot(keystoreMaxDepth);` | 153 | `let authorizationProof ← PP.BinaryMerkleRoot.circuit keystoreMaxDepth hK` | `hK` argument |
| 109 | `authorizationProof.leaf <== keyLeaf.keystoreLeaf;` | 154 | `leaf := keyLeaf` | convention |
| 110 | `authorizationProof.index <== keystoreLeafIndex;` | 154 | `index := input.keystoreLeafIndex` | convention; struct field order is `depth` then `index`, no effect on constraints |
| 111 | `authorizationProof.depth <== keystoreTreeDepth;` | 154 | `depth := input.keystoreTreeDepth` | convention |
| 112 | `for (var i = 0; i < keystoreMaxDepth; i++) {` | 155 | none (folded into the next row) | loop only wires an array |
| 113 | `authorizationProof.siblings[i] <== keystoreSiblings[i];` | 155 | `siblings := input.keystoreSiblings` | array wiring: whole vector |
| 115 | `authorizationProof.out === keystoreRoot;` | 156 | `authorizationProof === input.keystoreRoot` | |
| 126 | `component keystoreDepthRange = Num2Bits(6);` | 158 | `let _keystoreDepthRange ← Circomlib.Num2Bits.circuit 6 two_pow_6_lt input.keystoreTreeDepth` | `hn` is `two_pow_6_lt` (line 40); output discarded (convention) |
| 127 | `keystoreDepthRange.in <== keystoreTreeDepth;` | 158 | argument `input.keystoreTreeDepth` | convention |
| 129 | `component keystoreDepthCheck = LessEqThan(6);` | 159-160 | `let keystoreDepthCheck ← Circomlib.LessEqThan.circuit 6 two_pow_7_lt (input.keystoreTreeDepth, .const (keystoreMaxDepth : F))` | `two_pow_7_lt` (line 37) is the side condition |
| 130 | `keystoreDepthCheck.in[0] <== keystoreTreeDepth;` | 160 | first component of the pair | convention |
| 131 | `keystoreDepthCheck.in[1] <== keystoreMaxDepth;` | 160 | second component `.const (keystoreMaxDepth : F)` | template parameter as field constant |
| 132 | `keystoreDepthCheck.out === 1;` | 161 | `keystoreDepthCheck === 1` | |
| 155 | `for (var i = 0; i < nInputs; i++) {` | 163, 86-88 | `let nullifierHashes ← Circuit.mapFinRange nInputs (inputNote hS hA input)`; `inputNote ... (i : Fin nInputs)` | loop as `mapFinRange` returning `nullifierHashes[i]` (above); signals `inputCommitments[i]` and `labelHashes[i]` are local `let`s |
| 157 | `stateDepthRange[i] = Num2Bits(6);` | 90 | `let _stateDepthRange ← Circomlib.Num2Bits.circuit 6 two_pow_6_lt input.stateTreeDepth[i]` | `hn` argument; output discarded (convention) |
| 158 | `stateDepthRange[i].in <== stateTreeDepth[i];` | 90 | argument `input.stateTreeDepth[i]` | convention |
| 160 | `stateDepthCheck[i] = LessEqThan(6);` | 91-92 | `let stateDepthCheck ← Circomlib.LessEqThan.circuit 6 two_pow_7_lt (input.stateTreeDepth[i], .const (stateMaxDepth : F))` | |
| 161 | `stateDepthCheck[i].in[0] <== stateTreeDepth[i];` | 92 | first component | convention |
| 162 | `stateDepthCheck[i].in[1] <== stateMaxDepth;` | 92 | second component `.const (stateMaxDepth : F)` | template parameter as field constant |
| 163 | `stateDepthCheck[i].out === 1;` | 93 | `stateDepthCheck === 1` | |
| 165 | `associationSetDepthRange[i] = Num2Bits(6);` | 95-96 | `let _associationSetDepthRange ← Circomlib.Num2Bits.circuit 6 two_pow_6_lt input.associationSetTreeDepth[i]` | same as 157 |
| 166 | `associationSetDepthRange[i].in <== associationSetTreeDepth[i];` | 96 | argument | convention |
| 168 | `associationSetDepthCheck[i] = LessEqThan(6);` | 97-98 | `let associationSetDepthCheck ← Circomlib.LessEqThan.circuit 6 two_pow_7_lt (input.associationSetTreeDepth[i], .const (associationSetMaxDepth : F))` | |
| 169 | `associationSetDepthCheck[i].in[0] <== associationSetTreeDepth[i];` | 98 | first component | convention |
| 170 | `associationSetDepthCheck[i].in[1] <== associationSetMaxDepth;` | 98 | second component `.const (associationSetMaxDepth : F)` | template parameter as field constant |
| 171 | `associationSetDepthCheck[i].out === 1;` | 99 | `associationSetDepthCheck === 1` | |
| 174 | `valueRangeChecks[i] = Num2Bits(128);` | 101 | `let _valueRangeCheck ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.value[i]` | `hn` argument; output discarded (convention) |
| 175 | `valueRangeChecks[i].in <== value[i];` | 101 | argument `input.value[i]` | convention |
| 178 | `noteAddrHashers[i] = Poseidon(2);` | 103-104 | `let noteAddrHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[input.ownerAddress, input.noteSecret[i]]` | |
| 179 | `noteAddrHashers[i].inputs[0] <== ownerAddress;` | 104 | `#v[input.ownerAddress, ...]` | convention |
| 180 | `noteAddrHashers[i].inputs[1] <== noteSecret[i];` | 104 | `#v[..., input.noteSecret[i]]` | convention |
| 183 | `inputNoteCommitments[i] = NoteCommitment();` | 106 | `let inputNoteCommitment ← PP.NoteCommitment.circuit` | |
| 184 | `inputNoteCommitments[i].noteAddressHash <== noteAddrHashers[i].out;` | 107 | `noteAddressHash := noteAddrHasher` | convention |
| 185 | `inputNoteCommitments[i].tokenId <== tokenId;` | 107 | `tokenId := input.tokenId` | convention |
| 186 | `inputNoteCommitments[i].value <== value[i];` | 107 | `value := input.value[i]` | convention |
| 187 | `inputNoteCommitments[i].metadata <== 0;` | 108 | `metadata := 0` | literal `0` (convention) |
| 188 | `inputNoteCommitments[i].label <== label[i];` | 108 | `label := input.label[i]` | convention |
| 189 | `inputCommitments[i] <== inputNoteCommitments[i].commitment;` | 109 | `let inputCommitment := inputNoteCommitment` | no witness, no constraint (convention) |
| 193 | `timestampedLeafHashers[i] = Poseidon(3);` | 111 | `let timestampedLeafHasher ← Circomlib.Poseidon.Poseidon3.circuit` | |
| 194 | `timestampedLeafHashers[i].inputs[0] <== COMMITMENT_LEAF_TAG;` | 112 | `#v[.const COMMITMENT_LEAF_TAG, ...]` | `var` constant used as `.const` |
| 195 | `timestampedLeafHashers[i].inputs[1] <== inputCommitments[i];` | 112 | `#v[..., inputCommitment, ...]` | convention |
| 196 | `timestampedLeafHashers[i].inputs[2] <== timestamp[i];` | 112 | `#v[..., input.timestamp[i]]` | convention |
| 199 | `inputMerkleProofs[i] = BinaryMerkleRoot(stateMaxDepth);` | 114 | `let inputMerkleProof ← PP.BinaryMerkleRoot.circuit stateMaxDepth hS` | `hS` argument |
| 200 | `inputMerkleProofs[i].leaf <== timestampedLeafHashers[i].out;` | 115 | `leaf := timestampedLeafHasher` | convention |
| 201 | `inputMerkleProofs[i].index <== stateLeafIndex[i];` | 116 | `index := input.stateLeafIndex[i]` | convention |
| 202 | `inputMerkleProofs[i].depth <== stateTreeDepth[i];` | 115 | `depth := input.stateTreeDepth[i]` | convention |
| 203 | `for (var j = 0; j < stateMaxDepth; j++) {` | 116 | none (folded into the next row) | loop only wires an array |
| 204 | `inputMerkleProofs[i].siblings[j] <== stateSiblings[i][j];` | 116 | `siblings := input.stateSiblings[i]` | 2-D array: row `i` of the `ProvableVector` |
| 206 | `inputMerkleProofs[i].out === stateRoot;` | 117 | `inputMerkleProof === input.stateRoot` | |
| 212 | `labelHashers[i] = Poseidon(1);` | 119 | `let labelHasher ← Circomlib.Poseidon.circuit params_t2 #v[input.label[i]]` | `Poseidon(1)` convention |
| 213 | `labelHashers[i].inputs[0] <== label[i];` | 119 | `#v[input.label[i]]` | convention |
| 214 | `labelHashes[i] <== labelHashers[i].out;` | 120 | `let labelHash := labelHasher` | no witness, no constraint (convention) |
| 217 | `associationSetProofs[i] = BinaryMerkleRoot(associationSetMaxDepth);` | 121 | `let associationSetProof ← PP.BinaryMerkleRoot.circuit associationSetMaxDepth hA` | `hA` argument |
| 218 | `associationSetProofs[i].leaf <== labelHashes[i];` | 122 | `leaf := labelHash` | convention |
| 219 | `associationSetProofs[i].index <== associationSetLeafIndex[i];` | 123 | `index := input.associationSetLeafIndex[i]` | convention |
| 220 | `associationSetProofs[i].depth <== associationSetTreeDepth[i];` | 122 | `depth := input.associationSetTreeDepth[i]` | convention |
| 221 | `for (var j = 0; j < associationSetMaxDepth; j++) {` | 123 | none (folded into the next row) | loop only wires an array |
| 222 | `associationSetProofs[i].siblings[j] <== associationSetSiblings[i][j];` | 123 | `siblings := input.associationSetSiblings[i]` | 2-D array, row `i` |
| 224 | `associationSetProofs[i].out === associationSetRoot;` | 124 | `associationSetProof === input.associationSetRoot` | |
| 230 | `nullifierHashers[i] = Poseidon(2);` | 126 | `let nullifierHasher ← Circomlib.Poseidon.Poseidon2.circuit` | |
| 231 | `nullifierHashers[i].inputs[0] <== privateNullifyingKey;` | 127 | `#v[input.privateNullifyingKey, ...]` | convention |
| 232 | `nullifierHashers[i].inputs[1] <== inputCommitments[i];` | 127 | `#v[..., inputCommitment]` | convention |
| 233 | `nullifierHashes[i] <== nullifierHashers[i].out;` | 128 | `return nullifierHasher` | output `nullifierHashes[i]` is the component output (convention); `mapFinRange` collects the vector |
| 242 | `for (var j = 0; j < mOutputs; j++) {` | 165, 131-133 | `let outputCommitments ← Circuit.mapFinRange mOutputs (outputNote input)`; `outputNote ... (j : Fin mOutputs)` | loop as `mapFinRange` returning `outputCommitments[j]` |
| 244 | `outputValueRangeChecks[j] = Num2Bits(128);` | 134 | `let _outputValueRangeCheck ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.outputValue[j]` | `hn` argument; output discarded (convention) |
| 245 | `outputValueRangeChecks[j].in <== outputValue[j];` | 134 | argument `input.outputValue[j]` | convention |
| 248 | `outputNoteCommitments[j] = NoteCommitment();` | 135 | `let outputNoteCommitment ← PP.NoteCommitment.circuit` | |
| 249 | `outputNoteCommitments[j].noteAddressHash <== outputNoteAddressHash[j];` | 136 | `noteAddressHash := input.outputNoteAddressHash[j]` | convention |
| 250 | `outputNoteCommitments[j].tokenId <== tokenId;` | 136 | `tokenId := input.tokenId` | convention |
| 251 | `outputNoteCommitments[j].value <== outputValue[j];` | 137 | `value := input.outputValue[j]` | convention |
| 252 | `outputNoteCommitments[j].metadata <== 0;` | 137 | `metadata := 0` | literal `0` (convention) |
| 253 | `outputNoteCommitments[j].label <== outputLabel[j];` | 137 | `label := input.outputLabel[j]` | convention |
| 254 | `outputCommitments[j] <== outputNoteCommitments[j].commitment;` | 138 | `return outputNoteCommitment` | output is the component output (convention) |
| 260 | `component conservation = ValueConservation(nInputs, mOutputs);` | 167 | `PP.ValueConservation.circuit hsize` | `hsize` argument; no output, `main` of ValueConservation returns `unit` |
| 261 | `conservation.inputValues <== value;` | 168 | `inputValues := input.value` | array wiring as struct field |
| 262 | `conservation.inputLabels <== label;` | 168 | `inputLabels := input.label` | same |
| 263 | `conservation.outputValues <== outputValue;` | 168 | `outputValues := input.outputValue` | same |
| 264 | `conservation.outputLabels <== outputLabel;` | 169 | `outputLabels := input.outputLabel` | same |
| 265 | `conservation.amountOut <== amountOut;` | 169 | `amountOut := input.amountOut` | convention |
| 269 | `component amountOutIsZero = IsZero();` | 171 | `let amountOutIsZero ← Circomlib.IsZero.circuit input.amountOut` | |
| 270 | `amountOutIsZero.in <== amountOut;` | 171 | argument `input.amountOut` | convention |
| 276 | `(tokenId - tokenIdOut) * (1 - amountOutIsZero.out) === 0;` | 172 | `(input.tokenId - input.tokenIdOut) * (1 - amountOutIsZero) === 0` | |
| 285 | `contextSquared <== context * context;` | 174 | `let _contextSquared <== input.context * input.context` | new witness and its constraint, as in Circom; unused afterwards, as in the source |
| 49-50 (outputs) | `nullifierHashes`, `outputCommitments` | 175 | `return { nullifierHashes, outputCommitments }` | the two output arrays are the vectors returned by the two `mapFinRange` |

Order check: the Lean emits, in the Circom order, the two tokenId range checks, the
authDigest hasher, keyLeaf, authorizationProof and its `===`, the keystore depth range and check,
then per input `i` in order (state depth range and check, association depth range and check,
value range, noteAddrHasher, NoteCommitment, timestamped leaf hasher, state proof and `===`,
label hasher, association proof and `===`, nullifier hasher), then per output `j`, then
ValueConservation, `amountOutIsZero` with the token consistency constraint, and `contextSquared`.
No order difference. Note that the Circom loop is one `for` over `i` with all the components of
one index together, and `mapFinRange` also emits one index at a time, so the interleaving matches.

## Not in the copy

- The `main` component and public list: `main/deposit.circom` line 6,
  `component main {public[tokenId, value, context]} = Deposit();` (it includes
  `circuits/deposit.circom`, which includes `templates/Deposit.circom`), and circomkit's
  `circuits.json` (`deposit`: pubs `tokenId`, `value`, `context`). Deployed: `tokenId`, `value`,
  `context` public; `noteAddressHash`, `depositSecret` private.
- Where it is reflected: `PP/Export/DepositOps.lean` lines 14-17 and 25-26 give the input order
  (`tokenId`, `value`, `context`, `noteAddressHash`, `depositSecret`; variables 0..4, the order of
  `PP.Deposit.Inputs`) and the one output `outputCommitment`.
- CLean's Circom backend writes every circuit input as public (`R1CS.lean:139`, `:210`,
  `nPrvInputs = 0`). Inputs are laid out in declaration order, so the wire order matches
  circom's; only the header split differs. The comparison in `match/REPORT.md` decides what that
  means for the match level.
