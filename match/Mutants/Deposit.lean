import Clean.Backends.Circom.Compile
import Clean.Backends.Circom.R1CS
import Clean.Circomlib.Poseidon
import Clean.Circomlib.Bitify

/-!
# Seeded bugs in the Deposit copy

`honest` is the text of `PP/Circuit/Deposit.lean`'s `main` (proofs omitted); `d1` to `d12` each change it by one bug. This
file does not import `PP`: that `honest` is the copy is checked by comparing its export byte for byte with the export
of the copy (`match/REPORT.md`, "Seeded bugs in the Lean copy").

Run: `lake env lean --run match/Mutants/Deposit.lean <name> <dir>`; name is one of honest d1 .. d12.
Writes `<dir>/deposit.r1cs` and `<dir>/deposit.wasm` with CLean's Circom backend, as `PP/Export/DepositOps.lean` does.
-/

open Backends.Circom
open Specs.Poseidon (F BN254_PRIME)
open Specs.PoseidonOptimized (params_t3 params_t5 poseidon)

namespace Match.MutantsDeposit

instance : Fact (BN254_PRIME > 2) := ⟨by unfold BN254_PRIME BN254.scalarFieldSize; norm_num⟩
theorem two_pow_128_lt : 2^128 < BN254_PRIME := by unfold BN254_PRIME BN254.scalarFieldSize; norm_num
theorem two_pow_129_lt : 2^129 < BN254_PRIME := by unfold BN254_PRIME BN254.scalarFieldSize; norm_num
theorem two_pow_160_lt : 2^160 < BN254_PRIME := by unfold BN254_PRIME BN254.scalarFieldSize; norm_num
theorem two_pow_161_lt : 2^161 < BN254_PRIME := by unfold BN254_PRIME BN254.scalarFieldSize; norm_num

structure Inputs (F : Type) where
  tokenId : F
  value : F
  context : F
  noteAddressHash : F
  depositSecret : F
deriving ProvableStruct

abbrev Main := Var Inputs F → Circuit F (Var field F)

/-- The copy, unchanged. -/
def honest : Main := fun input => do
  let _valueRangeCheck ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.value
  let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon4.circuit
    #v[input.noteAddressHash, input.tokenId, input.value, 0]
  let precommitment := precommitmentHasher
  let labelHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, input.depositSecret]
  let label := labelHasher
  let commitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, label]
  let commitment := commitmentHasher
  let _contextSquared <== input.context * input.context
  return commitment

/-- d1: the 128-bit range check on `value` removed (audit finding AW-M-01). -/
def d1 : Main := fun input => do
  let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon4.circuit
    #v[input.noteAddressHash, input.tokenId, input.value, 0]
  let precommitment := precommitmentHasher
  let labelHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, input.depositSecret]
  let label := labelHasher
  let commitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, label]
  let commitment := commitmentHasher
  let _contextSquared <== input.context * input.context
  return commitment

/-- d2: the 160-bit range check on `tokenId` removed (audit finding INS-1). -/
def d2 : Main := fun input => do
  let _valueRangeCheck ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.value
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon4.circuit
    #v[input.noteAddressHash, input.tokenId, input.value, 0]
  let precommitment := precommitmentHasher
  let labelHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, input.depositSecret]
  let label := labelHasher
  let commitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, label]
  let commitment := commitmentHasher
  let _contextSquared <== input.context * input.context
  return commitment

/-- d3: the range check on `value` loosened to 129 bits. -/
def d3 : Main := fun input => do
  let _valueRangeCheck ← Circomlib.Num2Bits.circuit 129 two_pow_129_lt input.value
  let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon4.circuit
    #v[input.noteAddressHash, input.tokenId, input.value, 0]
  let precommitment := precommitmentHasher
  let labelHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, input.depositSecret]
  let label := labelHasher
  let commitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, label]
  let commitment := commitmentHasher
  let _contextSquared <== input.context * input.context
  return commitment

/-- d4: the range check on `tokenId` loosened to 161 bits. -/
def d4 : Main := fun input => do
  let _valueRangeCheck ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.value
  let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 161 two_pow_161_lt input.tokenId
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon4.circuit
    #v[input.noteAddressHash, input.tokenId, input.value, 0]
  let precommitment := precommitmentHasher
  let labelHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, input.depositSecret]
  let label := labelHasher
  let commitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, label]
  let commitment := commitmentHasher
  let _contextSquared <== input.context * input.context
  return commitment

/-- d5: the context binding (`contextSquared <== context * context`) removed. -/
def d5 : Main := fun input => do
  let _valueRangeCheck ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.value
  let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon4.circuit
    #v[input.noteAddressHash, input.tokenId, input.value, 0]
  let precommitment := precommitmentHasher
  let labelHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, input.depositSecret]
  let label := labelHasher
  let commitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, label]
  let commitment := commitmentHasher
  return commitment

/-- d6: `tokenId` and `value` swapped in the precommitment hash. -/
def d6 : Main := fun input => do
  let _valueRangeCheck ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.value
  let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon4.circuit
    #v[input.noteAddressHash, input.value, input.tokenId, 0]
  let precommitment := precommitmentHasher
  let labelHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, input.depositSecret]
  let label := labelHasher
  let commitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, label]
  let commitment := commitmentHasher
  let _contextSquared <== input.context * input.context
  return commitment

/-- d7: wrong constant: metadata 1 instead of 0 in the precommitment hash. -/
def d7 : Main := fun input => do
  let _valueRangeCheck ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.value
  let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon4.circuit
    #v[input.noteAddressHash, input.tokenId, input.value, 1]
  let precommitment := precommitmentHasher
  let labelHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, input.depositSecret]
  let label := labelHasher
  let commitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, label]
  let commitment := commitmentHasher
  let _contextSquared <== input.context * input.context
  return commitment

/-- d8: wrong input: the label hashes `noteAddressHash` where it should hash `depositSecret` (which is then unused). -/
def d8 : Main := fun input => do
  let _valueRangeCheck ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.value
  let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon4.circuit
    #v[input.noteAddressHash, input.tokenId, input.value, 0]
  let precommitment := precommitmentHasher
  let labelHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, input.noteAddressHash]
  let label := labelHasher
  let commitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, label]
  let commitment := commitmentHasher
  let _contextSquared <== input.context * input.context
  return commitment

/-- d9: dropped input: the commitment is Poseidon(precommitment, precommitment); `label` is not used. -/
def d9 : Main := fun input => do
  let _valueRangeCheck ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.value
  let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon4.circuit
    #v[input.noteAddressHash, input.tokenId, input.value, 0]
  let precommitment := precommitmentHasher
  let _labelHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, input.depositSecret]
  let commitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, precommitment]
  let commitment := commitmentHasher
  let _contextSquared <== input.context * input.context
  return commitment

/-- d10: the output is the precommitment; the final hash is computed and not used. -/
def d10 : Main := fun input => do
  let _valueRangeCheck ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.value
  let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon4.circuit
    #v[input.noteAddressHash, input.tokenId, input.value, 0]
  let precommitment := precommitmentHasher
  let labelHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, input.depositSecret]
  let label := labelHasher
  let _commitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, label]
  let _contextSquared <== input.context * input.context
  return precommitment

/-- d11: wrong arity: the precommitment is Poseidon(3) of noteAddressHash, tokenId and value (metadata dropped). -/
def d11 : Main := fun input => do
  let _valueRangeCheck ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.value
  let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon3.circuit
    #v[input.noteAddressHash, input.tokenId, input.value]
  let precommitment := precommitmentHasher
  let labelHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, input.depositSecret]
  let label := labelHasher
  let commitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, label]
  let commitment := commitmentHasher
  let _contextSquared <== input.context * input.context
  return commitment

/-- d12: the label hash takes its inputs in the other order. -/
def d12 : Main := fun input => do
  let _valueRangeCheck ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt input.value
  let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId
  let precommitmentHasher ← Circomlib.Poseidon.Poseidon4.circuit
    #v[input.noteAddressHash, input.tokenId, input.value, 0]
  let precommitment := precommitmentHasher
  let labelHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[input.depositSecret, precommitment]
  let label := labelHasher
  let commitmentHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[precommitment, label]
  let commitment := commitmentHasher
  let _contextSquared <== input.context * input.context
  return commitment

def byName : String → Option Main
  | "honest" => some honest
  | "d1" => some d1 | "d2" => some d2 | "d3" => some d3 | "d4" => some d4
  | "d5" => some d5 | "d6" => some d6 | "d7" => some d7 | "d8" => some d8
  | "d9" => some d9 | "d10" => some d10 | "d11" => some d11 | "d12" => some d12
  | _ => none

def numInputs : ℕ := 5
def inputNames : List String := ["tokenId", "value", "context", "noteAddressHash", "depositSecret"]

def ops (m : Main) : List (Operation F) :=
  (m (varFromOffset Inputs 0)).operations numInputs

def outputVars (m : Main) : Except String (List ℕ) :=
  [(m (varFromOffset Inputs 0)).output numInputs].mapM fun
    | .var v => .ok v.index
    | _ => .error "an output is not a single circuit variable"

end Match.MutantsDeposit

open Match.MutantsDeposit in
def main (args : List String) : IO UInt32 := do
  let name := args.headD "honest"
  let dir := args.getD 1 "match/work/lean-mutants-deposit"
  let some m := byName name | IO.eprintln s!"unknown mutant {name}"; return 1
  let dir := dir ++ "/" ++ name
  IO.FS.createDirAll dir
  let outs ← IO.ofExcept (outputVars m)
  let r1cs ← IO.ofExcept (compileR1CSBin BN254_PRIME numInputs inputNames outs (ops m) 4)
  IO.FS.writeBinFile (dir ++ "/deposit.r1cs") r1cs
  let wasm ← IO.ofExcept (compileModule BN254_PRIME numInputs inputNames outs (ops m) 4)
  IO.FS.writeBinFile (dir ++ "/deposit.wasm") wasm
  IO.println s!"{name}: wrote {dir}/deposit.r1cs ({r1cs.size} bytes), deposit.wasm ({wasm.size} bytes)"
  return 0
