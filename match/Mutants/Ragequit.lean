import Clean.Backends.Circom.Compile
import Clean.Backends.Circom.R1CS
import PP.Circuit.Ragequit

/-!
# Seeded bugs in the Ragequit copy, exported to .r1cs

`main fl` is the flagged copy of `PP.Ragequit.main` from `PP/Mutants/RagequitFlags.lean` (text of its `main`, same
flags): `depth6 = false` drops the `Num2Bits(6)` on `keystoreTreeDepth`; `nullifierCommit = false` hashes the note address
hash instead of the commitment into the nullifier; `token160 = false` drops the `Num2Bits(160)` on `tokenId`. With all flags
true the export must equal the export of the copy byte for byte (compared by sha256, `match/REPORT.md`).

Run from the repository root, after `lake build`: `lake env lean --run match/Mutants/Ragequit.lean <name> <dir>`;
name is one of honest, depth6, nullifier, token160. Writes `<dir>/ragequit.r1cs` and `<dir>/ragequit.wasm`.
-/

open Backends.Circom
open Specs.Poseidon (F BN254_PRIME)
open PP.Ragequit (Inputs Outputs)

namespace Match.MutantsRagequit

structure Flags where
  depth6 : Bool
  nullifierCommit : Bool
  token160 : Bool

def main' (fl : Flags) (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME)
    (input : Var (Inputs maxDepth) F) : Circuit F (Var Outputs F) := do
  -- TOKEN ID RANGE CHECK (flag token160)
  if fl.token160 then
    let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 PP.two_pow_160_lt input.tokenId
    pure ()
  -- 1. Validate keystoreTreeDepth <= maxDepth (flag depth6 on the Num2Bits(6))
  if fl.depth6 then
    let _keystoreDepthRange ← Circomlib.Num2Bits.circuit 6 PP.Ragequit.two_pow_6_lt
      input.keystoreTreeDepth
    pure ()
  let keystoreDepthCheck ← Circomlib.LessEqThan.circuit 6 PP.Ragequit.two_pow_7_lt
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
  -- NULLIFIER GENERATION (flag nullifierCommit on the second input)
  let nullifierHasher ← Circomlib.Poseidon.Poseidon2.circuit
    #v[input.privateNullifyingKey, bif fl.nullifierCommit then noteCommitment else noteAddrHasher]
  return { nullifierHash := nullifierHasher, commitment := commitment }

def depth : ℕ := 18
theorem two_pow_18_lt : 2^18 < BN254_PRIME := by
  unfold BN254_PRIME BN254.scalarFieldSize; norm_num
def numInputs : ℕ := 10 + depth + 1
def inputVars : Var (Inputs depth) F := varFromOffset (Inputs depth) 0

def flagsOf : String → Option Flags
  | "honest" => some ⟨true, true, true⟩
  | "depth6" => some ⟨false, true, true⟩
  | "nullifier" => some ⟨true, false, true⟩
  | "token160" => some ⟨true, true, false⟩
  | _ => none

def outputVarsOf (fl : Flags) : Except String (List ℕ) :=
  let o := (main' fl 18 two_pow_18_lt inputVars).output numInputs
  [o.nullifierHash, o.commitment].mapM fun
    | .var v => .ok v.index
    | _ => .error "an output is not a single circuit variable"

end Match.MutantsRagequit

open Match.MutantsRagequit in
def main (args : List String) : IO UInt32 := do
  let name := args.headD "honest"
  let dir := args.getD 1 "match/work/lean-mutants-ragequit"
  let some fl := flagsOf name | IO.eprintln s!"unknown mutant {name}"; return 1
  IO.FS.createDirAll dir
  let ops := (main' fl 18 two_pow_18_lt inputVars).operations numInputs
  let outs ← IO.ofExcept (outputVarsOf fl)
  let r1cs ← IO.ofExcept (compileR1CSBin BN254_PRIME numInputs [] outs ops 4)
  IO.FS.writeBinFile (dir ++ "/ragequit.r1cs") r1cs
  let wasm ← IO.ofExcept (compileModule BN254_PRIME numInputs [] outs ops 4)
  IO.FS.writeBinFile (dir ++ "/ragequit.wasm") wasm
  IO.println s!"{name}: wrote {dir}/ragequit.r1cs ({r1cs.size} bytes), ragequit.wasm ({wasm.size} bytes)"
  return 0
