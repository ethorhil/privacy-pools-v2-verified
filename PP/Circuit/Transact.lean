import Clean.Circomlib.Poseidon
import Clean.Circomlib.Bitify
import Clean.Circomlib.Comparators
import PP.Circuit.Field
import PP.Circuit.KeystoreLeaf
import PP.Circuit.NoteCommitment
import PP.Circuit.BinaryMerkleRoot
import PP.Circuit.ValueConservation

/-!
# Transact, copied from Privacy Pools v2

Source: `packages/circuits/circuits/templates/Transact.circom` at `v1.0.2`
(`1ee57b03a7a6a26a4bb70e9b3b49a4ca7fe2f6da`, blob `76907e64b5`), 286 lines. Line-by-line map:
`docs/mirror-map.md`. The source is the reference; it is not repeated here.

Generic in `nInputs`, `mOutputs` and the three depths, like the template. Deployed as
`Transact(N, M, 22, 18, 18)` for N, M in 1..5 with
`public[stateRoot, keystoreRoot, associationSetRoot, amountOut, tokenIdOut, context]`.

Conventions as in `PP/Circuit/NoteCommitment.lean`. The per-input loop (`for i < nInputs`) is
`Circuit.mapFinRange nInputs inputNote`, which returns `nullifierHashes[i]`; the per-output loop
is `Circuit.mapFinRange mOutputs outputNote`, which returns `outputCommitments[j]`. Inside them
`inputCommitments[i]` and `labelHashes[i]` are aliases of component outputs (no witness).
`contextSquared` is a new witness with its constraint.
-/

namespace PP.Transact

open Specs.Poseidon (F BN254_PRIME)
open Specs.PoseidonOptimized (params_t2 params_t3 params_t4 poseidon)

/-- `var COMMITMENT_LEAF_TAG` (Transact.circom:36). -/
def COMMITMENT_LEAF_TAG : F :=
  3791694183000795315792098099581407680958131641292811872617553086713867485913

theorem two_pow_7_lt : 2^(6+1) < BN254_PRIME := by
  unfold BN254_PRIME BN254.scalarFieldSize; norm_num

theorem two_pow_6_lt : 2^6 < BN254_PRIME := by
  unfold BN254_PRIME BN254.scalarFieldSize; norm_num

structure Inputs (nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth : ℕ)
    (F : Type) where
  -- public
  stateRoot : F
  keystoreRoot : F
  associationSetRoot : F
  amountOut : F
  tokenIdOut : F
  context : F
  -- private, authorization
  ownerAddress : F
  privateNullifyingKey : F
  privateRevocableKey : F
  keystoreLeafIndex : F
  keystoreSiblings : Vector F keystoreMaxDepth
  keystoreTreeDepth : F
  -- private, per input note
  noteSecret : Vector F nInputs
  value : Vector F nInputs
  label : Vector F nInputs
  tokenId : F
  stateLeafIndex : Vector F nInputs
  stateSiblings : ProvableVector (fields stateMaxDepth) nInputs F
  stateTreeDepth : Vector F nInputs
  associationSetLeafIndex : Vector F nInputs
  associationSetSiblings : ProvableVector (fields associationSetMaxDepth) nInputs F
  associationSetTreeDepth : Vector F nInputs
  timestamp : Vector F nInputs
  -- private, per output note
  outputNoteAddressHash : Vector F mOutputs
  outputValue : Vector F mOutputs
  outputLabel : Vector F mOutputs
deriving ProvableStruct

structure Outputs (nInputs mOutputs : ℕ) (F : Type) where
  nullifierHashes : Vector F nInputs
  outputCommitments : Vector F mOutputs
deriving ProvableStruct

variable {nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth : ℕ}

/-- One iteration of the input-note loop (Transact.circom, `for (var i = 0; i < nInputs; i++)`).
Returns `nullifierHashes[i]`. -/
def inputNote (hS : 2^stateMaxDepth < BN254_PRIME) (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) : Circuit F (Expression F) := do
  -- Validate stateTreeDepth[i] <= stateMaxDepth
  let _stateDepthRange ← Circomlib.Num2Bits.circuit 6 two_pow_6_lt input.stateTreeDepth[i]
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
  let _valueRangeCheck ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.value[i]
  -- Compute noteAddressHash = Poseidon(ownerAddress, noteSecret)
  let noteAddrHasher ← Circomlib.Poseidon.Poseidon2.circuit
    #v[input.ownerAddress, input.noteSecret[i]]
  -- Compute commitment using NoteCommitment helper
  let inputNoteCommitment ← PP.NoteCommitment.circuit
    { noteAddressHash := noteAddrHasher, tokenId := input.tokenId, value := input.value[i],
      metadata := 0, label := input.label[i] }
  let inputCommitment := inputNoteCommitment
  -- Timestamped state leaf: Poseidon(COMMITMENT_LEAF_TAG, commitment, timestamp)
  let timestampedLeafHasher ← Circomlib.Poseidon.Poseidon3.circuit
    #v[.const COMMITMENT_LEAF_TAG, inputCommitment, input.timestamp[i]]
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

/-! Cell counts of the parts, computed by the kernel (`rfl`). -/

theorem poseidon1_localLength (x : Var (fields (2 - 1)) F) :
    (Circomlib.Poseidon.circuit params_t2).localLength x = 401 := rfl

theorem poseidon2_localLength (x : Var (fields 2) F) :
    Circomlib.Poseidon.Poseidon2.circuit.localLength x = 496 := rfl

theorem poseidon3_localLength (x : Var (fields 3) F) :
    Circomlib.Poseidon.Poseidon3.circuit.localLength x = 577 := rfl

set_option maxRecDepth 8000 in
theorem noteCommitment_localLength (x : Var PP.NoteCommitment.Inputs F) :
    PP.NoteCommitment.circuit.localLength x = 1197 := rfl

theorem inputNote_localLength (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (n : ℕ) :
    (inputNote hS hA input i).localLength n = 3329 + 502 * stateMaxDepth + 502 * associationSetMaxDepth := by
  simp only [inputNote, circuit_norm, Circomlib.LessEqThan.circuit, Circomlib.LessThan.circuit,
    Circomlib.Num2Bits.circuit, PP.BinaryMerkleRoot.circuit, poseidon1_localLength,
    poseidon2_localLength, poseidon3_localLength, noteCommitment_localLength,
    PP.BinaryMerkleRoot.poseidon_localLength]
  split_ifs <;> omega

/-- One iteration of the output-note loop. Returns `outputCommitments[j]`. -/
def outputNote
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (j : Fin mOutputs) : Circuit F (Expression F) := do
  let _outputValueRangeCheck ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.outputValue[j]
  let outputNoteCommitment ← PP.NoteCommitment.circuit
    { noteAddressHash := input.outputNoteAddressHash[j], tokenId := input.tokenId,
      value := input.outputValue[j], metadata := 0, label := input.outputLabel[j] }
  return outputNoteCommitment

theorem outputNote_localLength
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (j : Fin mOutputs) (n : ℕ) :
    (outputNote input j).localLength n = 128 + 1197 := by
  simp only [outputNote, circuit_norm, Circomlib.Num2Bits.circuit, noteCommitment_localLength]

def main [NeZero nInputs] [NeZero mOutputs] (hsize : nInputs + mOutputs < 2^64)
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
  let nullifierHashes ← Circuit.mapFinRange nInputs (inputNote hS hA input)
    ⟨_, inputNote_localLength hS hA input⟩
  -- ===== OUTPUT NOTE CONSTRUCTION =====
  let outputCommitments ← Circuit.mapFinRange mOutputs (outputNote input)
    ⟨_, outputNote_localLength input⟩
  -- ===== 6. VALUE CONSERVATION =====
  PP.ValueConservation.circuit hsize
    { inputValues := input.value, inputLabels := input.label, outputValues := input.outputValue,
      outputLabels := input.outputLabel, amountOut := input.amountOut }
  -- tokenIdOut must equal tokenId when amountOut is non-zero
  let amountOutIsZero ← Circomlib.IsZero.circuit input.amountOut
  (input.tokenId - input.tokenIdOut) * (1 - amountOutIsZero) === 0
  -- Context binding
  let _contextSquared <== input.context * input.context
  return { nullifierHashes, outputCommitments }

/-! ## What the template computes

Assembled from the parts' descriptions (`PP.KeystoreLeaf`, `PP.BinaryMerkleRoot`,
`PP.NoteCommitment`, `PP.ValueConservation`, CLean's Num2Bits, LessEqThan and IsZero) and the
template's comments. -/

section Spec

variable {nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth : ℕ}
variable (input : Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth F)

/-- The keystore leaf for auth type 0. -/
def keystoreLeafOf : F :=
  poseidon params_t4
    #v[input.ownerAddress, PP.KeystoreLeaf.nullifyingKeyHashOf input.privateNullifyingKey,
      poseidon params_t3 #v[0, input.privateRevocableKey]]

/-- The commitment of input note `i`: `NoteCommitment(Poseidon(ownerAddress, noteSecret[i]),
tokenId, value[i], 0, label[i])`. -/
def inputCommitmentOf (i : Fin nInputs) : F :=
  poseidon params_t3
    #v[PP.NoteCommitment.precommitmentOf
        (poseidon params_t3 #v[input.ownerAddress, input.noteSecret[i]])
        input.tokenId input.value[i] 0, input.label[i]]

/-- The state-tree leaf of input note `i`: `Poseidon(COMMITMENT_LEAF_TAG, commitment, timestamp)`. -/
def stateLeafOf (i : Fin nInputs) : F :=
  poseidon params_t4 #v[COMMITMENT_LEAF_TAG, inputCommitmentOf input i, input.timestamp[i]]

/-- The commitment of output note `j`. -/
def outputCommitmentOf (j : Fin mOutputs) : F :=
  poseidon params_t3
    #v[PP.NoteCommitment.precommitmentOf input.outputNoteAddressHash[j] input.tokenId
        input.outputValue[j] 0, input.outputLabel[j]]

def conservationInputs : PP.ValueConservation.Inputs nInputs mOutputs F :=
  { inputValues := input.value, inputLabels := input.label, outputValues := input.outputValue,
    outputLabels := input.outputLabel, amountOut := input.amountOut }

/-- Everything but the outputs: what the constraints say about the inputs. -/
def InputFacts : Prop :=
  input.tokenId.val < 2^160 ∧
  input.tokenIdOut.val < 2^160 ∧
  -- keystore
  input.keystoreTreeDepth.val ≤ keystoreMaxDepth ∧
  input.keystoreLeafIndex.val < 2^keystoreMaxDepth ∧
  input.keystoreRoot = PP.BinaryMerkleRoot.nodeAt (keystoreLeafOf input) input.keystoreSiblings
    (Utils.Bits.fieldToBits keystoreMaxDepth input.keystoreLeafIndex) input.keystoreTreeDepth.val ∧
  -- every input note
  (∀ i : Fin nInputs,
    input.stateTreeDepth[i].val ≤ stateMaxDepth ∧
    input.associationSetTreeDepth[i].val ≤ associationSetMaxDepth ∧
    input.value[i].val < 2^128 ∧
    input.stateLeafIndex[i].val < 2^stateMaxDepth ∧
    input.stateRoot = PP.BinaryMerkleRoot.nodeAt (stateLeafOf input i) input.stateSiblings[i]
      (Utils.Bits.fieldToBits stateMaxDepth input.stateLeafIndex[i]) input.stateTreeDepth[i].val ∧
    input.associationSetLeafIndex[i].val < 2^associationSetMaxDepth ∧
    input.associationSetRoot = PP.BinaryMerkleRoot.nodeAt (poseidon params_t2 #v[input.label[i]])
      input.associationSetSiblings[i]
      (Utils.Bits.fieldToBits associationSetMaxDepth input.associationSetLeafIndex[i])
      input.associationSetTreeDepth[i].val) ∧
  -- every output note
  (∀ j : Fin mOutputs, input.outputValue[j].val < 2^128) ∧
  -- value conservation
  PP.ValueConservation.Spec (conservationInputs input) ∧
  -- token consistency: if amountOut ≠ 0 then tokenId = tokenIdOut
  (input.amountOut ≠ 0 → input.tokenId = input.tokenIdOut)

def Spec (output : Outputs nInputs mOutputs F) : Prop :=
  InputFacts input ∧
  (∀ i : Fin nInputs, output.nullifierHashes[i] =
    poseidon params_t3 #v[input.privateNullifyingKey, inputCommitmentOf input i]) ∧
  (∀ j : Fin mOutputs, output.outputCommitments[j] = outputCommitmentOf input j)

/-- What an honest prover supplies: the same facts about the inputs. -/
def ProverAssumptions : Prop := InputFacts input

end Spec

instance elaborated [NeZero nInputs] [NeZero mOutputs] (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME) :
    ElaboratedCircuit F
      (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth)
      (Outputs nInputs mOutputs) (main hsize hS hK hA) := by
  elaborate_circuit

end PP.Transact
