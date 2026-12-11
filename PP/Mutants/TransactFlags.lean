import PP.Mutants.TransactVC
import PP.Circuit.Transact
import PP.Main
import PP.Top.TransactSound

/-!
# Transact mutants: the flagged Transact and its reading

`inputNote fl`, `outputNote fl`, `main fl`: `PP.Transact.inputNote`, `outputNote`, `main` with
- `depth6` gating the `Num2Bits(6)` on `stateTreeDepth[i]`;
- `range128` gating the per-input and per-output `Num2Bits(128)` (and, inside VC, its three loops);
- `leafTag`: if off, the state leaf is `Poseidon(2)(inputCommitment, timestamp[i])` instead of
  `Poseidon(3)(COMMITMENT_LEAF_TAG, inputCommitment, timestamp[i])`;
- `tokenCons` gating `(tokenId - tokenIdOut) * (1 - amountOutIsZero) === 0` (the IsZero stays);
- the value-conservation call: the copy's bundle `PP.ValueConservation.circuit` when its three flags
  are on (`VC.main_copy`: the flagged VC main is then the copy's main), else `VC.circuit fl`.
Everything else literally as `PP/Circuit/Transact.lean`.

`copy_ops`: with `Flags.copy` the operations are the copy's, at every size (`rfl`).
`TSig fl`, `TAccepts fl`: `PP.Main.TSig` and `PP.Top.TAccepts` with the mutant's operations and
outputs; `TSig_copy`, `TAccepts_copy`: at `Flags.copy` they are the copy's readings.
-/

namespace PP.Mutants.Transact

open Specs.Poseidon (F BN254_PRIME)
open Specs.PoseidonOptimized (params_t2 params_t3 params_t4 poseidon)
open PP.Transact (Inputs Outputs COMMITMENT_LEAF_TAG two_pow_6_lt two_pow_7_lt)

variable {nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth : ℕ}

/-- `PP.Transact.inputNote`, flagged. -/
def inputNote (fl : Flags) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) : Circuit F (Expression F) := do
  -- Validate stateTreeDepth[i] <= stateMaxDepth
  let _stateDepthRange ← gate fl.depth6
    (Circomlib.Num2Bits.circuit 6 two_pow_6_lt input.stateTreeDepth[i]) (Vector.replicate 6 0)
  let stateDepthCheck ← Circomlib.LessEqThan.circuit 6 two_pow_7_lt
    (input.stateTreeDepth[i], .const (stateMaxDepth : F))
  stateDepthCheck === 1
  -- Validate associationSetTreeDepth[i] <= associationSetMaxDepth
  let _associationSetDepthRange ← Circomlib.Num2Bits.circuit 6 two_pow_6_lt
    input.associationSetTreeDepth[i]
  let associationSetDepthCheck ← Circomlib.LessEqThan.circuit 6 two_pow_7_lt
    (input.associationSetTreeDepth[i], .const (associationSetMaxDepth : F))
  associationSetDepthCheck === 1
  -- Range check: value < 2^128
  let _valueRangeCheck ← gate fl.range128
    (Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.value[i]) (Vector.replicate 128 0)
  -- Compute noteAddressHash = Poseidon(ownerAddress, noteSecret)
  let noteAddrHasher ← Circomlib.Poseidon.Poseidon2.circuit
    #v[input.ownerAddress, input.noteSecret[i]]
  -- Compute commitment using NoteCommitment helper
  let inputNoteCommitment ← PP.NoteCommitment.circuit
    { noteAddressHash := noteAddrHasher, tokenId := input.tokenId, value := input.value[i],
      metadata := 0, label := input.label[i] }
  let inputCommitment := inputNoteCommitment
  -- Timestamped state leaf: Poseidon(COMMITMENT_LEAF_TAG, commitment, timestamp)
  let timestampedLeafHasher ← (if fl.leafTag then
      Circomlib.Poseidon.Poseidon3.circuit
        #v[.const COMMITMENT_LEAF_TAG, inputCommitment, input.timestamp[i]]
    else
      Circomlib.Poseidon.Poseidon2.circuit #v[inputCommitment, input.timestamp[i]])
  -- Verify state tree inclusion
  let inputMerkleProof ← PP.BinaryMerkleRoot.circuit stateMaxDepth hS
    { leaf := timestampedLeafHasher, depth := input.stateTreeDepth[i],
      index := input.stateLeafIndex[i], siblings := input.stateSiblings[i] }
  inputMerkleProof === input.stateRoot
  -- ASP compliance: labelHash = Poseidon(label), inclusion in the association set
  let labelHasher ← Circomlib.Poseidon.circuit params_t2 #v[input.label[i]]
  let labelHash := labelHasher
  let associationSetProof ← PP.BinaryMerkleRoot.circuit associationSetMaxDepth hA
    { leaf := labelHash, depth := input.associationSetTreeDepth[i],
      index := input.associationSetLeafIndex[i], siblings := input.associationSetSiblings[i] }
  associationSetProof === input.associationSetRoot
  -- Nullifier generation
  let nullifierHasher ← Circomlib.Poseidon.Poseidon2.circuit
    #v[input.privateNullifyingKey, inputCommitment]
  return nullifierHasher

/-- Its cell count; at `Flags.copy` it is the copy's `3329 + 502 S + 502 A`. -/
def inputNoteLen (fl : Flags) (S A : ℕ) : ℕ :=
  3329 + 502 * S + 502 * A - (if fl.depth6 then 0 else 6) - (if fl.range128 then 0 else 128) -
    (if fl.leafTag then 0 else 81)

theorem inputNote_localLength (fl : Flags) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (n : ℕ) :
    (inputNote fl hS hA input i).localLength n =
      inputNoteLen fl stateMaxDepth associationSetMaxDepth := by
  obtain ⟨lt, d6, r, ih, pl, tc⟩ := fl
  cases lt <;> cases d6 <;> cases r <;>
  simp only [inputNote, inputNoteLen, gate, circuit_norm, ↓reduceIte, Bool.false_eq_true,
    Circomlib.LessEqThan.circuit, Circomlib.LessThan.circuit,
    Circomlib.Num2Bits.circuit, PP.BinaryMerkleRoot.circuit, PP.Transact.poseidon1_localLength,
    PP.Transact.poseidon2_localLength, PP.Transact.poseidon3_localLength,
    PP.Transact.noteCommitment_localLength, PP.BinaryMerkleRoot.poseidon_localLength] <;>
  split_ifs <;> omega

/-- `PP.Transact.outputNote`, flagged. -/
def outputNote (fl : Flags)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (j : Fin mOutputs) : Circuit F (Expression F) := do
  let _outputValueRangeCheck ← gate fl.range128
    (Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.outputValue[j]) (Vector.replicate 128 0)
  let outputNoteCommitment ← PP.NoteCommitment.circuit
    { noteAddressHash := input.outputNoteAddressHash[j], tokenId := input.tokenId,
      value := input.outputValue[j], metadata := 0, label := input.outputLabel[j] }
  return outputNoteCommitment

def outputNoteLen (fl : Flags) : ℕ := 128 + 1197 - (if fl.range128 then 0 else 128)

theorem outputNote_localLength (fl : Flags)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (j : Fin mOutputs) (n : ℕ) :
    (outputNote fl input j).localLength n = outputNoteLen fl := by
  obtain ⟨lt, d6, r, ih, pl, tc⟩ := fl
  cases r <;>
  simp only [outputNote, outputNoteLen, gate, circuit_norm, ↓reduceIte, Bool.false_eq_true,
    Circomlib.Num2Bits.circuit, PP.Transact.noteCommitment_localLength]

/-- The three VC flags are on: the copy's VC bundle is used. -/
def Flags.vcCopy (fl : Flags) : Bool := fl.range128 && fl.perLabel && fl.inherit

def main (fl : Flags) [NeZero nInputs] [NeZero mOutputs] (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F) :
    Circuit F (Var (Outputs nInputs mOutputs) F) := do
  -- ===== TOKEN ID RANGE CHECKS =====
  let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId
  let _tokenIdOutRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenIdOut
  -- ===== AUTHORIZATION VERIFICATION =====
  let authDigestHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[0, input.privateRevocableKey]
  let keyLeaf ← PP.KeystoreLeaf.circuit
    { ownerAddress := input.ownerAddress, privateNullifyingKey := input.privateNullifyingKey,
      authDigest := authDigestHasher }
  let authorizationProof ← PP.BinaryMerkleRoot.circuit keystoreMaxDepth hK
    { leaf := keyLeaf, depth := input.keystoreTreeDepth, index := input.keystoreLeafIndex,
      siblings := input.keystoreSiblings }
  authorizationProof === input.keystoreRoot
  -- ===== TREE DEPTH VALIDATION =====
  let _keystoreDepthRange ← Circomlib.Num2Bits.circuit 6 two_pow_6_lt input.keystoreTreeDepth
  let keystoreDepthCheck ← Circomlib.LessEqThan.circuit 6 two_pow_7_lt
    (input.keystoreTreeDepth, .const (keystoreMaxDepth : F))
  keystoreDepthCheck === 1
  -- ===== INPUT NOTE VERIFICATION =====
  let nullifierHashes ← Circuit.mapFinRange nInputs (inputNote fl hS hA input)
    ⟨_, inputNote_localLength fl hS hA input⟩
  -- ===== OUTPUT NOTE CONSTRUCTION =====
  let outputCommitments ← Circuit.mapFinRange mOutputs (outputNote fl input)
    ⟨_, outputNote_localLength fl input⟩
  -- ===== 6. VALUE CONSERVATION =====
  if fl.vcCopy then
    PP.ValueConservation.circuit hsize
      { inputValues := input.value, inputLabels := input.label, outputValues := input.outputValue,
        outputLabels := input.outputLabel, amountOut := input.amountOut }
  else
    VC.circuit fl hsize
      { inputValues := input.value, inputLabels := input.label, outputValues := input.outputValue,
        outputLabels := input.outputLabel, amountOut := input.amountOut }
  -- tokenIdOut must equal tokenId when amountOut is non-zero
  let amountOutIsZero ← Circomlib.IsZero.circuit input.amountOut
  gate fl.tokenCons ((input.tokenId - input.tokenIdOut) * (1 - amountOutIsZero) === 0) ()
  -- Context binding
  let _contextSquared <== input.context * input.context
  return { nullifierHashes, outputCommitments }

instance elaborated (fl : Flags) [NeZero nInputs] [NeZero mOutputs] (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME) :
    ElaboratedCircuit F
      (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth)
      (Outputs nInputs mOutputs) (main fl hsize hS hK hA) := by
  elaborate_circuit

/-- At `Flags.copy` the flagged main is the copy's main. -/
theorem main_copy [NeZero nInputs] [NeZero mOutputs] (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME) :
    main Flags.copy hsize hS hK hA = PP.Transact.main hsize hS hK hA := rfl

/-! ## What an honest prover of the mutant supplies -/

section Facts

variable (fl : Flags)
variable (input : Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth F)

/-- The state leaf the mutant hashes. -/
def stateLeafOf (i : Fin nInputs) : F :=
  if fl.leafTag then PP.Transact.stateLeafOf input i
  else poseidon params_t3 #v[PP.Transact.inputCommitmentOf input i, input.timestamp[i]]

/-- `PP.Transact.InputFacts` with the facts of the removed lines dropped: the value ranges
without `range128`, the token consistency without `tokenCons`, the VC facts replaced by
`VC.ProverAssumptions fl` when a VC flag is off, the state leaf by `stateLeafOf fl`. -/
def InputFacts : Prop :=
  input.tokenId.val < 2^160 ∧
  input.tokenIdOut.val < 2^160 ∧
  -- keystore
  input.keystoreTreeDepth.val ≤ keystoreMaxDepth ∧
  input.keystoreLeafIndex.val < 2^keystoreMaxDepth ∧
  input.keystoreRoot = PP.BinaryMerkleRoot.nodeAt (PP.Transact.keystoreLeafOf input)
    input.keystoreSiblings
    (Utils.Bits.fieldToBits keystoreMaxDepth input.keystoreLeafIndex) input.keystoreTreeDepth.val ∧
  -- every input note
  (∀ i : Fin nInputs,
    input.stateTreeDepth[i].val ≤ stateMaxDepth ∧
    input.associationSetTreeDepth[i].val ≤ associationSetMaxDepth ∧
    (fl.range128 = true → input.value[i].val < 2^128) ∧
    input.stateLeafIndex[i].val < 2^stateMaxDepth ∧
    input.stateRoot = PP.BinaryMerkleRoot.nodeAt (stateLeafOf fl input i) input.stateSiblings[i]
      (Utils.Bits.fieldToBits stateMaxDepth input.stateLeafIndex[i]) input.stateTreeDepth[i].val ∧
    input.associationSetLeafIndex[i].val < 2^associationSetMaxDepth ∧
    input.associationSetRoot = PP.BinaryMerkleRoot.nodeAt (poseidon params_t2 #v[input.label[i]])
      input.associationSetSiblings[i]
      (Utils.Bits.fieldToBits associationSetMaxDepth input.associationSetLeafIndex[i])
      input.associationSetTreeDepth[i].val) ∧
  -- every output note
  (∀ j : Fin mOutputs, fl.range128 = true → input.outputValue[j].val < 2^128) ∧
  -- value conservation
  (if fl.vcCopy then PP.ValueConservation.Spec (PP.Transact.conservationInputs input)
   else VC.ProverAssumptions fl (PP.Transact.conservationInputs input)) ∧
  -- token consistency
  (fl.tokenCons = true → input.amountOut ≠ 0 → input.tokenId = input.tokenIdOut)

end Facts

/-! ## The reading, as `PP/Main.lean` and `PP/Top/TransactSound.lean` -/

open PP.Main (pathOf)
open PP.Main.Transact (two_pow_22_lt two_pow_18_lt inputVars numInputs)
open PPStatement (TransactPublic TransactWitness)

section
variable (fl : Flags) (n m : ℕ) [NeZero n] [NeZero m] (hsize : n + m < 2^64)

def ops : Operations F :=
  (main fl hsize two_pow_22_lt two_pow_18_lt two_pow_18_lt (inputVars n m)).operations
    (numInputs n m)

def outputVars : Var (PP.Transact.Outputs n m) F :=
  (main fl hsize two_pow_22_lt two_pow_18_lt two_pow_18_lt (inputVars n m)).output
    (numInputs n m)

/-- `PP.Main.Transact.SigOf` with the mutant's operations and outputs. -/
def SigOf (s : Fin (n + m + 6) → PPStatement.F) (w : PPStatement.TransactWitness n m) : Prop :=
  ∃ env : Environment F,
    (ops fl n m hsize).ConstraintsHold env ∧
    (let e := eval env (inputVars n m)
     -- the six public inputs
     e.stateRoot = s ⟨n + m, by omega⟩ ∧ e.keystoreRoot = s ⟨n + m + 1, by omega⟩ ∧
     e.associationSetRoot = s ⟨n + m + 2, by omega⟩ ∧ e.amountOut = s ⟨n + m + 3, by omega⟩ ∧
     e.tokenIdOut = s ⟨n + m + 4, by omega⟩ ∧ e.context = s ⟨n + m + 5, by omega⟩ ∧
     -- the private inputs
     e.ownerAddress = w.owner ∧ e.privateNullifyingKey = w.nullifyingKey ∧
     e.privateRevocableKey = w.revocableKey ∧
     pathOf e.keystoreSiblings e.keystoreLeafIndex e.keystoreTreeDepth = w.keystorePath ∧
     (∀ i : Fin n, w.inputs i =
       { secret := e.noteSecret[i], value := e.value[i], token := e.tokenId,
         label := e.label[i], timestamp := e.timestamp[i],
         statePath := pathOf e.stateSiblings[i] e.stateLeafIndex[i] e.stateTreeDepth[i],
         aspPath := pathOf e.associationSetSiblings[i] e.associationSetLeafIndex[i]
           e.associationSetTreeDepth[i] }) ∧
     (∀ j : Fin m, w.outputs j =
       { addrHash := e.outputNoteAddressHash[j], token := e.tokenId, value := e.outputValue[j],
         label := e.outputLabel[j] })) ∧
    (let o := eval env (outputVars fl n m hsize)
     (∀ i : Fin n, o.nullifierHashes[i] = s ⟨i, by omega⟩) ∧
     (∀ j : Fin m, o.outputCommitments[j] = s ⟨n + j, by omega⟩))

/-- With `Flags.copy`, the operations are the copy's. -/
theorem copy_ops : ops Flags.copy n m hsize = PP.Main.Transact.ops n m hsize := rfl

theorem copy_outputVars : outputVars Flags.copy n m hsize = PP.Main.Transact.outputVars n m hsize :=
  rfl

end

/-- `PP.Main.TSig` for the mutant. -/
def TSig (fl : Flags) (n m : ℕ) (s : Fin (n + m + 6) → PPStatement.F)
    (w : PPStatement.TransactWitness n m) : Prop :=
  if h : 0 < n ∧ 0 < m ∧ n + m < 2^64 then
    haveI : NeZero n := ⟨by omega⟩
    haveI : NeZero m := ⟨by omega⟩
    SigOf fl n m h.2.2 s w
  else False

/-- `PP.Top.TAccepts` for the mutant. -/
def TAccepts (fl : Flags) (n m : ℕ) (pub : TransactPublic n m) (w : TransactWitness n m) : Prop :=
  ∃ s, TransactPublic.ofSignals n m s = pub ∧ TSig fl n m s w

theorem TSig_copy : TSig Flags.copy = PP.Main.TSig := rfl

theorem TAccepts_copy : TAccepts Flags.copy = PP.Top.TAccepts := rfl

end PP.Mutants.Transact
