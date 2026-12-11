import Clean.Circomlib.Poseidon

/-!
# NoteCommitment, copied from Privacy Pools v2

Source: `packages/circuits/circuits/templates/helpers/NoteCommitment.circom` at `v1.0.2`
(`1ee57b03a7a6a26a4bb70e9b3b49a4ca7fe2f6da`, blob `094def1f9b`). Line-by-line map:
`docs/mirror-map.md`.

```
template NoteCommitment() {
    signal input noteAddressHash;  // Poseidon(ownerAddressHash, noteSecret)
    signal input tokenId;          // uint256(tokenAddress) - ERC20 token address (caller range-checks to 160 bits)
    signal input value;            // Token amount (caller range-checks to 128 bits)
    signal input metadata;         // Extra information
    signal input label;            // Lineage identifier

    signal output commitment;      // Final note commitment

    signal precommitment;

    // 1. Compute precommitment
    component precommitmentHasher = Poseidon(4);
    precommitmentHasher.inputs[0] <== noteAddressHash;
    precommitmentHasher.inputs[1] <== tokenId;
    precommitmentHasher.inputs[2] <== value;
    precommitmentHasher.inputs[3] <== metadata;
    precommitment <== precommitmentHasher.out;

    // 2. Compute final commitment
    component commitmentHasher = Poseidon(2);
    commitmentHasher.inputs[0] <== precommitment;
    commitmentHasher.inputs[1] <== label;
    commitment <== commitmentHasher.out;
}
```

Conventions (`docs/mirror-map.md`, "Conventions used in every copy"): a component's
input signal is the expression passed to the subcircuit; a signal assigned from a component's
output is that output, with no extra witness and no constraint.
-/

namespace PP.NoteCommitment

open Specs.Poseidon (F)
open Specs.PoseidonOptimized (params_t3 params_t5 poseidon)

structure Inputs (F : Type) where
  noteAddressHash : F
  tokenId : F
  value : F
  metadata : F
  label : F
deriving ProvableStruct

def main (input : Var Inputs F) : Circuit F (Var field F) := do
  -- 1. Compute precommitment
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon4.circuit
    #v[input.noteAddressHash, input.tokenId, input.value, input.metadata]
  let precommitment := precommitmentHasher
  -- 2. Compute final commitment
  let commitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, input.label]
  return commitmentHasher

/-- The precommitment, as the template's comment describes it:
`Poseidon(noteAddressHash, tokenId, value, metadata)`. -/
def precommitmentOf (noteAddressHash tokenId value metadata : F) : F :=
  poseidon params_t5 #v[noteAddressHash, tokenId, value, metadata]

/-- What the template computes, from its comment: `commitment = Poseidon(precommitment, label)`. -/
def Spec (input : Inputs F) (commitment : F) : Prop :=
  commitment = poseidon params_t3
    #v[precommitmentOf input.noteAddressHash input.tokenId input.value input.metadata, input.label]

instance elaborated : ElaboratedCircuit F Inputs field main := by
  elaborate_circuit

theorem soundness : Soundness F main (fun _ => True) Spec := by
  circuit_proof_start [Circomlib.Poseidon.circuit, Circomlib.Poseidon.Spec,
    Circomlib.Poseidon.Poseidon2.circuit, Circomlib.Poseidon.Poseidon4.circuit]
  obtain ⟨h_pre, h_comm⟩ := h_holds
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_assoc] at h_pre h_comm ⊢
  have h := h_comm.trans
    (congrArg (fun z => poseidon params_t3 #v[z, input_label]) h_pre)
  refine Eq.trans (congrArg env.get ?_) h
  omega

theorem completeness : Completeness F main (fun _ => True) := by
  circuit_proof_start [Circomlib.Poseidon.circuit,
    Circomlib.Poseidon.Poseidon2.circuit, Circomlib.Poseidon.Poseidon4.circuit]

def circuit : FormalCircuit F Inputs field where
  main := main
  elaborated := elaborated
  Spec := Spec
  soundness := soundness
  completeness := completeness

end PP.NoteCommitment
