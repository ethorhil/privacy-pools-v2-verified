import Clean.Circomlib.Poseidon
import Clean.Circomlib.Bitify
import Clean.Circomlib.Comparators
import PP.Circuit.Field
import PP.Circuit.KeystoreLeaf
import PP.Circuit.NoteCommitment
import PP.Circuit.BinaryMerkleRoot

/-!
# Ragequit, copied from Privacy Pools v2

Source: `packages/circuits/circuits/templates/Ragequit.circom` at `v1.0.2`
(`1ee57b03a7a6a26a4bb70e9b3b49a4ca7fe2f6da`, blob `19f9a23bf6`). Line-by-line map:
`docs/mirror-map.md`. Comments of the source shortened; the source is the reference.

```
template Ragequit(maxDepth) {
    signal input keystoreRoot;
    signal input ownerAddress;
    signal input value;
    signal input tokenId;
    signal input label;

    signal output nullifierHash;
    signal output commitment;

    signal input noteSecret;
    signal input metadata;

    signal input privateNullifyingKey;
    signal input privateRevocableKey;
    signal input keystoreLeafIndex;
    signal input keystoreSiblings[maxDepth];
    signal input keystoreTreeDepth;

    component tokenIdRangeCheck = Num2Bits(160);
    tokenIdRangeCheck.in <== tokenId;

    component keystoreDepthRange = Num2Bits(6);
    keystoreDepthRange.in <== keystoreTreeDepth;

    component keystoreDepthCheck = LessEqThan(6);
    keystoreDepthCheck.in[0] <== keystoreTreeDepth;
    keystoreDepthCheck.in[1] <== maxDepth;
    keystoreDepthCheck.out === 1;

    component authDigestHasher = Poseidon(2);
    authDigestHasher.inputs[0] <== 0;  // AUTH_TYPE.DIRECT_KEY
    authDigestHasher.inputs[1] <== privateRevocableKey;

    component keyLeaf = KeystoreLeaf();
    keyLeaf.ownerAddress <== ownerAddress;
    keyLeaf.privateNullifyingKey <== privateNullifyingKey;
    keyLeaf.authDigest <== authDigestHasher.out;

    component authorizationProof = BinaryMerkleRoot(maxDepth);
    authorizationProof.leaf <== keyLeaf.keystoreLeaf;
    authorizationProof.index <== keystoreLeafIndex;
    authorizationProof.depth <== keystoreTreeDepth;
    for (var i = 0; i < maxDepth; i++) {
        authorizationProof.siblings[i] <== keystoreSiblings[i];
    }
    authorizationProof.out === keystoreRoot;

    component noteAddrHasher = Poseidon(2);
    noteAddrHasher.inputs[0] <== ownerAddress;
    noteAddrHasher.inputs[1] <== noteSecret;

    component noteCommitment = NoteCommitment();
    noteCommitment.noteAddressHash <== noteAddrHasher.out;
    noteCommitment.tokenId <== tokenId;
    noteCommitment.value <== value;
    noteCommitment.metadata <== metadata;
    noteCommitment.label <== label;

    commitment <== noteCommitment.commitment;

    component nullifierHasher = Poseidon(2);
    nullifierHasher.inputs[0] <== privateNullifyingKey;
    nullifierHasher.inputs[1] <== noteCommitment.commitment;
    nullifierHash <== nullifierHasher.out;
}
```

Conventions as in `PP/Circuit/NoteCommitment.lean`. Deployed as
`component main {public[keystoreRoot, ownerAddress, value, tokenId, label]} = Ragequit(18);`.
-/

namespace PP.Ragequit

open Specs.Poseidon (F BN254_PRIME)
open Specs.PoseidonOptimized (params_t3 poseidon)

theorem two_pow_7_lt : 2^(6+1) < BN254_PRIME := by
  unfold BN254_PRIME BN254.scalarFieldSize; norm_num

theorem two_pow_6_lt : 2^6 < BN254_PRIME := by
  unfold BN254_PRIME BN254.scalarFieldSize; norm_num

structure Inputs (maxDepth : ℕ) (F : Type) where
  keystoreRoot : F
  ownerAddress : F
  value : F
  tokenId : F
  label : F
  noteSecret : F
  metadata : F
  privateNullifyingKey : F
  privateRevocableKey : F
  keystoreLeafIndex : F
  keystoreSiblings : Vector F maxDepth
  keystoreTreeDepth : F
deriving ProvableStruct

structure Outputs (F : Type) where
  nullifierHash : F
  commitment : F
deriving ProvableStruct

def main (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) (input : Var (Inputs maxDepth) F) :
    Circuit F (Var Outputs F) := do
  -- TOKEN ID RANGE CHECK
  let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId
  -- 1. Validate keystoreTreeDepth <= maxDepth
  let _keystoreDepthRange ← Circomlib.Num2Bits.circuit 6 two_pow_6_lt input.keystoreTreeDepth
  let keystoreDepthCheck ← Circomlib.LessEqThan.circuit 6 two_pow_7_lt
    (input.keystoreTreeDepth, .const (maxDepth : F))
  keystoreDepthCheck === 1
  -- 2. Compute authDigest for authType = 0
  let authDigestHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[0, input.privateRevocableKey]
  -- 3. Compute keystore leaf using helper
  let keyLeaf ← PP.KeystoreLeaf.circuit
    { ownerAddress := input.ownerAddress, privateNullifyingKey := input.privateNullifyingKey,
      authDigest := authDigestHasher }
  -- 4. Verify keystore inclusion
  let authorizationProof ← PP.BinaryMerkleRoot.circuit maxDepth hn
    { leaf := keyLeaf, depth := input.keystoreTreeDepth, index := input.keystoreLeafIndex,
      siblings := input.keystoreSiblings }
  authorizationProof === input.keystoreRoot
  -- NOTE COMMITMENT RECONSTRUCTION
  let noteAddrHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[input.ownerAddress, input.noteSecret]
  let noteCommitment ← PP.NoteCommitment.circuit
    { noteAddressHash := noteAddrHasher, tokenId := input.tokenId, value := input.value,
      metadata := input.metadata, label := input.label }
  let commitment := noteCommitment
  -- NULLIFIER GENERATION
  let nullifierHasher ← Circomlib.Poseidon.Poseidon2.circuit
    #v[input.privateNullifyingKey, noteCommitment]
  return { nullifierHash := nullifierHasher, commitment := commitment }

/-! ## What the template computes

Assembled from the parts' descriptions (`PP.KeystoreLeaf.Spec`, `PP.BinaryMerkleRoot.Spec`,
`PP.NoteCommitment.Spec`, CLean's Num2Bits and LessEqThan) and the template's comments. -/

/-- The keystore leaf for auth type 0: `KeystoreLeaf(ownerAddress, privateNullifyingKey,
Poseidon(0, privateRevocableKey))`. -/
def keystoreLeafOf {maxDepth : ℕ} (input : Inputs maxDepth F) : F :=
  poseidon Specs.PoseidonOptimized.params_t4
    #v[input.ownerAddress, PP.KeystoreLeaf.nullifyingKeyHashOf input.privateNullifyingKey,
      poseidon params_t3 #v[0, input.privateRevocableKey]]

/-- The note commitment: `NoteCommitment(Poseidon(ownerAddress, noteSecret), tokenId, value,
metadata, label)`. -/
def commitmentOf {maxDepth : ℕ} (input : Inputs maxDepth F) : F :=
  poseidon params_t3
    #v[PP.NoteCommitment.precommitmentOf (poseidon params_t3 #v[input.ownerAddress, input.noteSecret])
        input.tokenId input.value input.metadata, input.label]

def Spec (maxDepth : ℕ) (input : Inputs maxDepth F) (output : Outputs F) : Prop :=
  input.tokenId.val < 2^160 ∧
  input.keystoreTreeDepth.val ≤ maxDepth ∧
  input.keystoreLeafIndex.val < 2^maxDepth ∧
  input.keystoreRoot = PP.BinaryMerkleRoot.nodeAt (keystoreLeafOf input) input.keystoreSiblings
    (Utils.Bits.fieldToBits maxDepth input.keystoreLeafIndex) input.keystoreTreeDepth.val ∧
  output.commitment = commitmentOf input ∧
  output.nullifierHash = poseidon params_t3 #v[input.privateNullifyingKey, commitmentOf input]

/-- What an honest prover supplies: the range facts and the root that the constraints force. -/
def ProverAssumptions (maxDepth : ℕ) (input : Inputs maxDepth F) : Prop :=
  input.tokenId.val < 2^160 ∧
  input.keystoreTreeDepth.val ≤ maxDepth ∧
  input.keystoreLeafIndex.val < 2^maxDepth ∧
  input.keystoreRoot = PP.BinaryMerkleRoot.nodeAt (keystoreLeafOf input) input.keystoreSiblings
    (Utils.Bits.fieldToBits maxDepth input.keystoreLeafIndex) input.keystoreTreeDepth.val

instance elaborated (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) :
    ElaboratedCircuit F (Inputs maxDepth) Outputs (main maxDepth hn) := by
  elaborate_circuit

/-- Hypotheses: `hn` (Num2Bits(maxDepth) in CLean) and `hmax : maxDepth < 2^6`, the assumption
of CLean's `LessEqThan(6)` on its constant input. Both are conditions on the parameter (18 when
deployed). -/
theorem soundness (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) (hmax : maxDepth < 2^6) :
    GeneralFormalCircuit.Soundness F (Input := Inputs maxDepth) (Output := Outputs)
      (main maxDepth hn) (fun _ _ => True)
      (fun input output _ => Spec maxDepth input output) := by
  circuit_proof_start [Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
    Circomlib.Poseidon.circuit, Circomlib.Poseidon.Spec, Circomlib.Poseidon.Poseidon2.circuit,
    PP.KeystoreLeaf.circuit, PP.BinaryMerkleRoot.circuit, PP.NoteCommitment.circuit]
  obtain ⟨⟨hTok, -⟩, ⟨hD6, -⟩, hLe, hOne, hAuth, hLeaf, hBMR, hEqR, hNA, hC, hN⟩ := h_holds
  simp only [PP.KeystoreLeaf.Spec, PP.BinaryMerkleRoot.Spec, PP.NoteCommitment.Spec] at hLeaf hBMR hC
  obtain ⟨hIdx, hRoot⟩ := hBMR
  have hmv : ZMod.val (maxDepth : F) = maxDepth :=
    ZMod.val_natCast_of_lt (by have := two_pow_6_lt; omega)
  rw [hmv] at hLe
  have hle := hLe ⟨hD6, hmax⟩
  have hdepth : ZMod.val input_keystoreTreeDepth ≤ maxDepth := by
    by_contra hc
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hle
    exact one_ne_zero (hOne.symm.trans hle)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hdepth)] at hRoot
  have hL := hLeaf.trans (congrArg (fun z => poseidon Specs.PoseidonOptimized.params_t4
    #v[input_ownerAddress, PP.KeystoreLeaf.nullifyingKeyHashOf input_privateNullifyingKey, z]) hAuth)
  have hC' := hC.trans (congrArg (fun z => poseidon params_t3
    #v[PP.NoteCommitment.precommitmentOf z input_tokenId input_value input_metadata, input_label])
    (Eq.trans (congrArg env.get (by omega)) hNA))
  simp only [keystoreLeafOf, commitmentOf]
  refine ⟨hTok, hdepth, hIdx, ?_, ?_, ?_⟩
  · refine hEqR.symm.trans (Eq.trans (congrArg env.get (by omega)) (hRoot.trans ?_))
    exact congrArg (fun z => PP.BinaryMerkleRoot.nodeAt z input_keystoreSiblings
      (Utils.Bits.fieldToBits maxDepth input_keystoreLeafIndex) (ZMod.val input_keystoreTreeDepth))
      (Eq.trans (congrArg env.get (by omega)) hL)
  · exact Eq.trans (congrArg env.get (by omega)) hC'
  · exact Eq.trans (congrArg env.get (by omega)) (hN.trans (congrArg
      (fun z => poseidon params_t3 #v[input_privateNullifyingKey, z])
      (Eq.trans (congrArg env.get (by omega)) hC')))

theorem completeness (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) (hmax : maxDepth < 2^6) :
    GeneralFormalCircuit.Completeness F (Input := Inputs maxDepth) (Output := Outputs)
      (main maxDepth hn) (fun input _ _ => ProverAssumptions maxDepth input)
      (fun _ _ _ => True) := by
  circuit_proof_start [Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
    Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
    PP.KeystoreLeaf.circuit, PP.BinaryMerkleRoot.circuit, PP.NoteCommitment.circuit]
  obtain ⟨-, -, hLe, hAuth, hLeaf, hBMR, -⟩ := h_env
  obtain ⟨hTok, hdepth, hIdx, hRootA⟩ := h_assumptions
  simp only [Circomlib.Poseidon.Spec, PP.KeystoreLeaf.Spec, PP.BinaryMerkleRoot.Spec,
    PP.BinaryMerkleRoot.ProverAssumptions] at hAuth hLeaf hBMR ⊢
  have hmv : ZMod.val (maxDepth : F) = maxDepth :=
    ZMod.val_natCast_of_lt (by have := two_pow_6_lt; omega)
  have hD6 : ZMod.val input_keystoreTreeDepth < 2^6 := by omega
  rw [hmv] at hLe
  have hle := hLe ⟨hD6, hmax⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hdepth)] at hle
  obtain ⟨-, hRoot⟩ := hBMR hIdx
  rw [ite_eq_left_of_eq_true _ _ (eq_true hdepth)] at hRoot
  have hL := hLeaf.trans (congrArg (fun z => poseidon Specs.PoseidonOptimized.params_t4
    #v[input_ownerAddress, PP.KeystoreLeaf.nullifyingKeyHashOf input_privateNullifyingKey, z]) hAuth)
  simp only [keystoreLeafOf] at hRootA
  refine ⟨hTok, hD6, ⟨hD6, by rw [hmv]; exact hmax⟩, hle, hIdx, ?_⟩
  refine Eq.trans (congrArg env.get (by omega)) (hRoot.trans (Eq.trans ?_ hRootA.symm))
  exact congrArg (fun z => PP.BinaryMerkleRoot.nodeAt z input_keystoreSiblings
    (Utils.Bits.fieldToBits maxDepth input_keystoreLeafIndex) (ZMod.val input_keystoreTreeDepth))
    (Eq.trans (congrArg env.get (by omega)) hL)

end PP.Ragequit
