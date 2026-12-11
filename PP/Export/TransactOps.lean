import Clean.Backends.Circom.Compile
import Clean.Backends.Circom.R1CS
import PP.Circuit.Transact

/-!
# Export of the Transact copy `Transact(N, M, 22, 18, 18)` to snarkjs files

Writes `<dir>/transact_NxM.r1cs`, `.r1cs.json` and `.wasm` with CLean's Circom backend
(`Clean/Backends/Circom`, trusted, not verified). Nothing hand-written sits between
`PP.Transact.main` and these files. The executable is `PP/Export/Transact.lean`
(`lake env lean --run PP/Export/Transact.lean <N> <M> <dir>`).

Inputs are variables `0..numInputs-1` in the order of `PP.Transact.Inputs` (the Circom declaration
order), `numInputs N M = 30 + 48 N + 3 M`. Input names are not passed (as in the Ragequit export),
so `inputNames` is empty. The backend makes every input public. Outputs follow `PP.Transact.Outputs`
(nullifierHashes[0..N-1], outputCommitments[0..M-1]).
-/

open Backends.Circom
open Specs.Poseidon (F BN254_PRIME)

namespace PP.Export.Transact

theorem two_pow_22_lt : 2^22 < BN254_PRIME := by
  unfold BN254_PRIME BN254.scalarFieldSize; norm_num

theorem two_pow_18_lt : 2^18 < BN254_PRIME := by
  unfold BN254_PRIME BN254.scalarFieldSize; norm_num

/-- Field elements of `Inputs N M 22 18 18`: 6 public, 4 + 18 + 1 authorization, 3N + 1 + (1 + 22 +
1 + 1 + 18 + 1 + 1)N per input note, 3M per output note. -/
def numInputs (N M : ℕ) : ℕ := 30 + 48 * N + 3 * M

example (N M : ℕ) : size (PP.Transact.Inputs N M 22 18 18) = numInputs N M := by
  simp only [numInputs, circuit_norm]
  ring

def inputNames : List String := []

variable (N M : ℕ) [NeZero N] [NeZero M] (hsize : N + M < 2^64)

def inputVars : Var (PP.Transact.Inputs N M 22 18 18) F :=
  varFromOffset (PP.Transact.Inputs N M 22 18 18) 0

def ops : List (Operation F) :=
  (PP.Transact.main hsize two_pow_22_lt two_pow_18_lt two_pow_18_lt (inputVars N M)).operations
    (numInputs N M)

def outputExprs : List (Expression F) :=
  let o := (PP.Transact.main hsize two_pow_22_lt two_pow_18_lt two_pow_18_lt
    (inputVars N M)).output (numInputs N M)
  o.nullifierHashes.toList ++ o.outputCommitments.toList

/-- The output variable indices; fails if an output is not a plain variable. -/
def outputVars : Except String (List ℕ) :=
  (outputExprs N M hsize).mapM fun
    | .var v => .ok v.index
    | _ => .error "an output is not a single circuit variable"

end PP.Export.Transact
