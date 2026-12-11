import Clean.Circomlib.Poseidon
import Clean.Circomlib.Bitify
import PP.Circuit.Field

/-!
# Deposit, copied from Privacy Pools v2

Source: `packages/circuits/circuits/templates/Deposit.circom` at `v1.0.2`
(`1ee57b03a7a6a26a4bb70e9b3b49a4ca7fe2f6da`, blob `863ddff6f2`). Line-by-line map:
`docs/mirror-map.md`. The template does not use `NoteCommitment`; it hashes inline.

```
template Deposit() {
    // Public inputs
    signal input tokenId;        // uint256(tokenAddress)
    signal input value;          // Amount being deposited
    signal input context;        // Commitment to deposit details

    // Private inputs
    signal input noteAddressHash;    // Poseidon(ownerAddress, noteSecret)
    signal input depositSecret;      // Random secret for private label computation

    signal output outputCommitment;  // Final commitment for tree insertion

    signal precommitment;
    signal label;
    signal commitment;

    // 1. Range check: value < 2^128
    component valueRangeCheck = Num2Bits(128);
    valueRangeCheck.in <== value;

    // 1.5 Range check: tokenId < 2^160 (matches EVM address bit-width onchain).
    component tokenIdRangeCheck = Num2Bits(160);
    tokenIdRangeCheck.in <== tokenId;

    // 2. Compute precommitment = Poseidon(noteAddressHash, tokenId, value, metadata)
    // Note that metadata is for future features, for now it is hardcoded to 0.
    component precommitmentHasher = Poseidon(4);
    precommitmentHasher.inputs[0] <== noteAddressHash;
    precommitmentHasher.inputs[1] <== tokenId;
    precommitmentHasher.inputs[2] <== value;
    precommitmentHasher.inputs[3] <== 0;  // metadata = 0
    precommitment <== precommitmentHasher.out;

    // 3. Compute label = Poseidon(precommitment, depositSecret)
    component labelHasher = Poseidon(2);
    labelHasher.inputs[0] <== precommitment;
    labelHasher.inputs[1] <== depositSecret;
    label <== labelHasher.out;

    // 4. Compute final commitment = Poseidon(precommitment, label)
    component commitmentHasher = Poseidon(2);
    commitmentHasher.inputs[0] <== precommitment;
    commitmentHasher.inputs[1] <== label;
    commitment <== commitmentHasher.out;

    // 5. Context binding
    signal contextSquared;
    contextSquared <== context * context;

    // 6. Output constraint
    outputCommitment <== commitment;
}
```

(Long comments of the source shortened here; the source is the reference.) Conventions as in
`PP/Circuit/NoteCommitment.lean`. `contextSquared` is assigned from an expression, so it is a new
witness with its constraint. The outputs of the two `Num2Bits` are not used, as in the source.
Deployed as `component main {public[tokenId, value, context]} = Deposit();`.
-/

namespace PP.Deposit

open Specs.Poseidon (F BN254_PRIME)
open Specs.PoseidonOptimized (params_t3 params_t5 poseidon)

structure Inputs (F : Type) where
  tokenId : F
  value : F
  context : F
  noteAddressHash : F
  depositSecret : F
deriving ProvableStruct

def main (input : Var Inputs F) : Circuit F (Var field F) := do
  -- 1. Range check: value < 2^128
  let _valueRangeCheck ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.value
  -- 1.5 Range check: tokenId < 2^160
  let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId
  -- 2. Compute precommitment
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon4.circuit
    #v[input.noteAddressHash, input.tokenId, input.value, 0]
  let precommitment := precommitmentHasher
  -- 3. Compute label
  let labelHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, input.depositSecret]
  let label := labelHasher
  -- 4. Compute final commitment
  let commitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, label]
  let commitment := commitmentHasher
  -- 5. Context binding
  let _contextSquared <== input.context * input.context
  -- 6. Output constraint
  return commitment

/-! ## What the template computes

From its comments: the precommitment is `Poseidon(noteAddressHash, tokenId, value, 0)`, the label
is `Poseidon(precommitment, depositSecret)`, the commitment is `Poseidon(precommitment, label)`,
value is below `2^128` and tokenId below `2^160`. `context` enters only through `contextSquared`,
which no clause mentions. -/

def precommitmentOf (input : Inputs F) : F :=
  poseidon params_t5 #v[input.noteAddressHash, input.tokenId, input.value, 0]

def labelOf (input : Inputs F) : F :=
  poseidon params_t3 #v[precommitmentOf input, input.depositSecret]

def commitmentOf (input : Inputs F) : F :=
  poseidon params_t3 #v[precommitmentOf input, labelOf input]

def Spec (input : Inputs F) (outputCommitment : F) : Prop :=
  input.value.val < 2^128 ∧
  input.tokenId.val < 2^160 ∧
  outputCommitment = commitmentOf input

/-- What an honest prover supplies: the two range checks' prover assumptions. -/
def ProverAssumptions (input : Inputs F) : Prop :=
  input.value.val < 2^128 ∧ input.tokenId.val < 2^160

instance elaborated : ElaboratedCircuit F Inputs field main := by
  elaborate_circuit

theorem soundness :
    GeneralFormalCircuit.Soundness F (Input := Inputs) (Output := field) main
      (fun _ _ => True) (fun input output _ => Spec input output) := by
  circuit_proof_start [Circomlib.Num2Bits.circuit, Circomlib.Poseidon.circuit,
    Circomlib.Poseidon.Spec, Circomlib.Poseidon.Poseidon2.circuit,
    Circomlib.Poseidon.Poseidon4.circuit]
  obtain ⟨⟨hv, -⟩, ⟨ht, -⟩, hP, hL, hC, -⟩ := h_holds
  refine ⟨hv, ht, ?_⟩
  simp only [commitmentOf, labelOf, precommitmentOf]
  have hL' := hL.trans (congrArg (fun z => poseidon params_t3 #v[z, input_depositSecret]) hP)
  have h := hC.trans (congrArg₂ (fun a b => poseidon params_t3 #v[a, b]) hP hL')
  exact Eq.trans (congrArg env.get (by omega)) h

theorem completeness :
    GeneralFormalCircuit.Completeness F (Input := Inputs) (Output := field) main
      (fun input _ _ => ProverAssumptions input) (fun _ _ _ => True) := by
  circuit_proof_start [Circomlib.Num2Bits.circuit, Circomlib.Poseidon.circuit,
    Circomlib.Poseidon.Poseidon2.circuit, Circomlib.Poseidon.Poseidon4.circuit]
  obtain ⟨-, -, -, -, -, hCtx⟩ := h_env
  exact ⟨h_assumptions.1, h_assumptions.2, Eq.trans (congrArg env.get (by omega)) hCtx⟩

end PP.Deposit
