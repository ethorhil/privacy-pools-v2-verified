import Clean.Circomlib.Poseidon

/-!
# KeystoreLeaf, copied from Privacy Pools v2

Source: `packages/circuits/circuits/templates/helpers/KeystoreLeaf.circom` at `v1.0.2`
(`1ee57b03a7a6a26a4bb70e9b3b49a4ca7fe2f6da`, blob `567aaa0748`). Line-by-line map:
`docs/mirror-map.md`.

```
template KeystoreLeaf() {
    signal input ownerAddress;           // uint256(ownerAddress)
    signal input privateNullifyingKey;   // Immutable nullifying key
    signal input authDigest;             // Pre-computed by caller based on authType

    signal output keystoreLeaf;       // Final leaf for keystore tree

    signal nullifyingKeyHash;

    // 1. Hash nullifying key
    component nullifyingKeyHasher = Poseidon(1);
    nullifyingKeyHasher.inputs[0] <== privateNullifyingKey;
    nullifyingKeyHash <== nullifyingKeyHasher.out;

    // 2. Compute final leaf
    component leafHasher = Poseidon(3);
    leafHasher.inputs[0] <== ownerAddress;
    leafHasher.inputs[1] <== nullifyingKeyHash;
    leafHasher.inputs[2] <== authDigest;
    keystoreLeaf <== leafHasher.out;
}
```

Conventions as in `PP/Circuit/NoteCommitment.lean`.
-/

namespace PP.KeystoreLeaf

open Specs.Poseidon (F)
open Specs.PoseidonOptimized (params_t2 params_t4 poseidon)

structure Inputs (F : Type) where
  ownerAddress : F
  privateNullifyingKey : F
  authDigest : F
deriving ProvableStruct

def main (input : Var Inputs F) : Circuit F (Var field F) := do
  -- 1. Hash nullifying key
  let nullifyingKeyHasher ← Circomlib.Poseidon.circuit params_t2 #v[input.privateNullifyingKey]
  let nullifyingKeyHash := nullifyingKeyHasher
  -- 2. Compute final leaf
  let leafHasher ← Circomlib.Poseidon.Poseidon3.circuit
    #v[input.ownerAddress, nullifyingKeyHash, input.authDigest]
  return leafHasher

/-- From the template's comment: `nullifyingKeyHash = Poseidon(privateNullifyingKey)`. -/
def nullifyingKeyHashOf (privateNullifyingKey : F) : F :=
  poseidon params_t2 #v[privateNullifyingKey]

/-- From the template's comment: `keystoreLeaf = Poseidon(ownerAddress, nullifyingKeyHash,
authDigest)`. -/
def Spec (input : Inputs F) (keystoreLeaf : F) : Prop :=
  keystoreLeaf = poseidon params_t4
    #v[input.ownerAddress, nullifyingKeyHashOf input.privateNullifyingKey, input.authDigest]

instance elaborated : ElaboratedCircuit F Inputs field main := by
  elaborate_circuit

theorem soundness : Soundness F main (fun _ => True) Spec := by
  circuit_proof_start [Circomlib.Poseidon.circuit, Circomlib.Poseidon.Spec,
    Circomlib.Poseidon.Poseidon3.circuit]
  obtain ⟨h_nk, h_leaf⟩ := h_holds
  have h := h_leaf.trans
    (congrArg (fun z => poseidon params_t4 #v[input_ownerAddress, z, input_authDigest]) h_nk)
  exact Eq.trans (congrArg env.get (by omega)) h

theorem completeness : Completeness F main (fun _ => True) := by
  circuit_proof_start [Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon3.circuit]

def circuit : FormalCircuit F Inputs field where
  main := main
  elaborated := elaborated
  Spec := Spec
  soundness := soundness
  completeness := completeness

end PP.KeystoreLeaf
