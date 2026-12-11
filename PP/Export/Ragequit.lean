import Clean.Backends.Circom.Compile
import Clean.Backends.Circom.R1CS
import PP.Export.RagequitOps

/-! Executable: writes the snarkjs files for the definitions in `PP/Export/RagequitOps.lean`. -/

open Backends.Circom
open Specs.Poseidon (F BN254_PRIME)

open PP.Export.Ragequit in
def main (args : List String) : IO UInt32 := do
  let dir := args.headD "build-artifacts/ragequit"
  IO.FS.createDirAll dir
  let outs ← IO.ofExcept outputVars
  IO.println s!"{numInputs} inputs at variables 0..{numInputs - 1}; output variables {outs}"
  let r1cs ← IO.ofExcept (compileR1CSBin BN254_PRIME numInputs inputNames outs ops 4)
  IO.FS.writeBinFile (dir ++ "/ragequit.r1cs") r1cs
  let json ← IO.ofExcept (compileR1CS BN254_PRIME numInputs inputNames outs ops 4)
  IO.FS.writeFile (dir ++ "/ragequit.r1cs.json") json
  let wasm ← IO.ofExcept (compileModule BN254_PRIME numInputs inputNames outs ops 4)
  IO.FS.writeBinFile (dir ++ "/ragequit.wasm") wasm
  IO.println s!"wrote {dir}/ragequit.r1cs ({r1cs.size} bytes), ragequit.r1cs.json, ragequit.wasm ({wasm.size} bytes)"
  return 0
