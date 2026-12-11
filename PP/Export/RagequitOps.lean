import Clean.Backends.Circom.Compile
import Clean.Backends.Circom.R1CS
import PP.Circuit.Ragequit

/-!
# Export of the Ragequit copy at depth 18 to snarkjs files

Writes `<dir>/ragequit.r1cs`, `<dir>/ragequit.r1cs.json` and `<dir>/ragequit.wasm` with CLean's
Circom backend (`Clean/Backends/Circom`, trusted, not verified). Nothing hand-written sits between
`PP.Ragequit.main 18` and these files.

The executable is `PP/Export/Ragequit.lean`
(`lake env lean --run PP/Export/Ragequit.lean <dir>`).

Inputs are variables 0..28 in the order of `PP.Ragequit.Inputs` (the Circom declaration order):
keystoreRoot, ownerAddress, value, tokenId, label, noteSecret, metadata, privateNullifyingKey,
privateRevocableKey, keystoreLeafIndex (variables 0..9), keystoreSiblings[18] (10..27),
keystoreTreeDepth (28). Input names are not passed (the backend wants
one name per field element, none for arrays), so `inputNames` is empty. The backend makes every
input public. Outputs follow `PP.Ragequit.Outputs` (nullifierHash, commitment).
-/

open Backends.Circom
open Specs.Poseidon (F BN254_PRIME)

namespace PP.Export.Ragequit

def depth : ℕ := 18

theorem two_pow_18_lt : 2^18 < BN254_PRIME := by
  unfold BN254_PRIME BN254.scalarFieldSize; norm_num

def numInputs : ℕ := 10 + depth + 1

def inputNames : List String := []

def inputVars : Var (PP.Ragequit.Inputs depth) F := varFromOffset (PP.Ragequit.Inputs depth) 0

def ops : List (Operation F) :=
  (PP.Ragequit.main 18 two_pow_18_lt inputVars).operations numInputs

def outputExprs : List (Expression F) :=
  let o := (PP.Ragequit.main 18 two_pow_18_lt inputVars).output numInputs
  [o.nullifierHash, o.commitment]

/-- The output variable indices; fails if an output is not a plain variable. -/
def outputVars : Except String (List ℕ) :=
  outputExprs.mapM fun
    | .var v => .ok v.index
    | _ => .error "an output is not a single circuit variable"

end PP.Export.Ragequit
