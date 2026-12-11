import Clean.Backends.Circom.Compile
import Clean.Backends.Circom.R1CS
import PP.Export.TransactOps

/-! Executable: writes the snarkjs files for the definitions in `PP/Export/TransactOps.lean`.
Usage: `lake env lean --run PP/Export/Transact.lean <N> <M> [dir]`, N, M in 1..5. -/

open Backends.Circom
open Specs.Poseidon (F BN254_PRIME)

open PP.Export.Transact in
def run (N M : ℕ) [NeZero N] [NeZero M] (hsize : N + M < 2^64) (dir : String) : IO UInt32 := do
  IO.FS.createDirAll dir
  let outs ← IO.ofExcept (outputVars N M hsize)
  let n := numInputs N M
  IO.println s!"{n} inputs at variables 0..{n - 1}; output variables {outs}"
  let name := s!"transact_{N}x{M}"
  let r1cs ← IO.ofExcept (compileR1CSBin BN254_PRIME n inputNames outs (ops N M hsize) 4)
  IO.FS.writeBinFile (dir ++ "/" ++ name ++ ".r1cs") r1cs
  let json ← IO.ofExcept (compileR1CS BN254_PRIME n inputNames outs (ops N M hsize) 4)
  IO.FS.writeFile (dir ++ "/" ++ name ++ ".r1cs.json") json
  let wasm ← IO.ofExcept (compileModule BN254_PRIME n inputNames outs (ops N M hsize) 4)
  IO.FS.writeBinFile (dir ++ "/" ++ name ++ ".wasm") wasm
  IO.println s!"wrote {dir}/{name}.r1cs ({r1cs.size} bytes), .r1cs.json, .wasm ({wasm.size} bytes)"
  return 0

def main (args : List String) : IO UInt32 := do
  let some N := args[0]? >>= String.toNat? | do IO.eprintln "usage: <N> <M> [dir]"; return 1
  let some M := args[1]? >>= String.toNat? | do IO.eprintln "usage: <N> <M> [dir]"; return 1
  let dir := args[2]?.getD s!"build-artifacts/transact_{N}x{M}"
  match N, M with
  | 1, 1 => run 1 1 (by decide) dir
  | 1, 2 => run 1 2 (by decide) dir
  | 1, 3 => run 1 3 (by decide) dir
  | 1, 4 => run 1 4 (by decide) dir
  | 1, 5 => run 1 5 (by decide) dir
  | 2, 1 => run 2 1 (by decide) dir
  | 2, 2 => run 2 2 (by decide) dir
  | 2, 3 => run 2 3 (by decide) dir
  | 2, 4 => run 2 4 (by decide) dir
  | 2, 5 => run 2 5 (by decide) dir
  | 3, 1 => run 3 1 (by decide) dir
  | 3, 2 => run 3 2 (by decide) dir
  | 3, 3 => run 3 3 (by decide) dir
  | 3, 4 => run 3 4 (by decide) dir
  | 3, 5 => run 3 5 (by decide) dir
  | 4, 1 => run 4 1 (by decide) dir
  | 4, 2 => run 4 2 (by decide) dir
  | 4, 3 => run 4 3 (by decide) dir
  | 4, 4 => run 4 4 (by decide) dir
  | 4, 5 => run 4 5 (by decide) dir
  | 5, 1 => run 5 1 (by decide) dir
  | 5, 2 => run 5 2 (by decide) dir
  | 5, 3 => run 5 3 (by decide) dir
  | 5, 4 => run 5 4 (by decide) dir
  | 5, 5 => run 5 5 (by decide) dir
  | _, _ => do IO.eprintln "N and M must be in 1..5"; return 1
