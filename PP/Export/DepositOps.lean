import Clean.Backends.Circom.Compile
import Clean.Backends.Circom.R1CS
import PP.Circuit.Deposit

/-!
# Export of the Deposit copy to snarkjs files

Writes `<dir>/deposit.r1cs`, `<dir>/deposit.r1cs.json` and `<dir>/deposit.wasm` with CLean's
Circom backend (`Clean/Backends/Circom`, trusted, not verified). Nothing hand-written sits between
`PP.Deposit.main` and these files.

The executable is `PP/Export/Deposit.lean`.

Inputs are variables 0..4 in the order of `PP.Deposit.Inputs` (tokenId, value, context,
noteAddressHash, depositSecret), named as in the Circom template. The deployed circuit has the
first three public and the last two private; the backend makes all of them public inputs. The
one output is `outputCommitment`.
-/

open Backends.Circom
open Specs.Poseidon (F BN254_PRIME)

namespace PP.Export.Deposit

def numInputs : ℕ := 5
def inputNames : List String := ["tokenId", "value", "context", "noteAddressHash", "depositSecret"]

def ops : List (Operation F) :=
  (PP.Deposit.main (varFromOffset PP.Deposit.Inputs 0)).operations numInputs

def outputExprs : List (Expression F) :=
  [(PP.Deposit.main (varFromOffset PP.Deposit.Inputs 0)).output numInputs]

/-- The output variable indices; fails if an output is not a plain variable. -/
def outputVars : Except String (List ℕ) :=
  outputExprs.mapM fun
    | .var v => .ok v.index
    | _ => .error "an output is not a single circuit variable"

end PP.Export.Deposit
