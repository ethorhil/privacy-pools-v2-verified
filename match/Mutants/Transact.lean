import Clean.Backends.Circom.Compile
import Clean.Backends.Circom.R1CS
import PP.Mutants.TransactFlagsDefs

/-!
# Seeded bugs in the Transact copy, exported to .r1cs

The flagged `PP.Mutants.Transact.main` is the one of `PP/Mutants/TransactFlags.lean` (up to its section "The reading", with
`PP/Mutants/TransactVC.lean`; compiled in the scratch folder `match/work/proof-scratch` as module `PP.Mutants.TransactFlagsDefs`, the file
cut before the reading, imports of the statement package dropped). With all flags true it is the copy's main (`main_copy`, `rfl`).
Flags: leafTag (state leaf without COMMITMENT_LEAF_TAG), depth6 (no `Num2Bits(6)` on `stateTreeDepth[i]`), range128 (the `Num2Bits(128)`
checks of the values), inherit (the output-label inheritance loop), perLabel (the per-label `LessEqThan(128)`), tokenCons (the
token-consistency row). Names: honest leaftag depth6 range128 inherit perlabel tokencons.

Run: `LEAN_PATH=<scratch build>:<this package's build> lean --run match/Mutants/Transact.lean <name> <N> <M> <dir>` (see tools/match-lean-mutants-transact.sh).
Writes `<dir>/transact_NxM.r1cs` and `.wasm` with CLean's Circom backend, as `PP/Export/Transact.lean` does.
-/

open Backends.Circom
open Specs.Poseidon (F BN254_PRIME)
open PP.Mutants.Transact (Flags)

theorem two_pow_22_lt' : 2^22 < BN254_PRIME := by
  unfold BN254_PRIME BN254.scalarFieldSize; norm_num
theorem two_pow_18_lt' : 2^18 < BN254_PRIME := by
  unfold BN254_PRIME BN254.scalarFieldSize; norm_num

def numInputs' (N M : ℕ) : ℕ := 30 + 48 * N + 3 * M

def flagsOf : String → Option Flags
  | "honest" => some ⟨true, true, true, true, true, true⟩
  | "leaftag" => some ⟨false, true, true, true, true, true⟩
  | "depth6" => some ⟨true, false, true, true, true, true⟩
  | "range128" => some ⟨true, true, false, true, true, true⟩
  | "inherit" => some ⟨true, true, true, false, true, true⟩
  | "perlabel" => some ⟨true, true, true, true, false, true⟩
  | "tokencons" => some ⟨true, true, true, true, true, false⟩
  | _ => none

def runT (fl : Flags) (name : String) (N M : ℕ) [NeZero N] [NeZero M] (hsize : N + M < 2^64) (dir : String) : IO UInt32 := do
  IO.FS.createDirAll dir
  let inputVars : Var (PP.Transact.Inputs N M 22 18 18) F := varFromOffset (PP.Transact.Inputs N M 22 18 18) 0
  let n := numInputs' N M
  let c := PP.Mutants.Transact.main fl hsize two_pow_22_lt' two_pow_18_lt' two_pow_18_lt' inputVars
  let ops := c.operations n
  let o := c.output n
  let outExprs := o.nullifierHashes.toList ++ o.outputCommitments.toList
  let outs ← IO.ofExcept (outExprs.mapM fun
    | .var v => .ok v.index
    | _ => .error "an output is not a single circuit variable")
  let r1cs ← IO.ofExcept (compileR1CSBin BN254_PRIME n [] outs ops 4)
  IO.FS.writeBinFile (dir ++ s!"/transact_{N}x{M}.r1cs") r1cs
  let wasm ← IO.ofExcept (compileModule BN254_PRIME n [] outs ops 4)
  IO.FS.writeBinFile (dir ++ s!"/transact_{N}x{M}.wasm") wasm
  IO.println s!"{name} {N}x{M}: wrote {dir}/transact_{N}x{M}.r1cs ({r1cs.size} bytes), wasm ({wasm.size} bytes)"
  return 0

def main (args : List String) : IO UInt32 := do
  let name := args.headD "honest"
  let some fl := flagsOf name | IO.eprintln s!"unknown mutant {name}"; return 1
  let some N := args[1]? >>= String.toNat? | do IO.eprintln "usage: <name> <N> <M> <dir>"; return 1
  let some M := args[2]? >>= String.toNat? | do IO.eprintln "usage: <name> <N> <M> <dir>"; return 1
  let dir := args.getD 3 "match/work/lean-mutants-transact"
  match N, M with
  | 1, 1 => runT fl name 1 1 (by decide) dir
  | 2, 2 => runT fl name 2 2 (by decide) dir
  | 5, 5 => runT fl name 5 5 (by decide) dir
  | _, _ => do IO.eprintln "N x M must be 1x1, 2x2 or 5x5"; return 1
