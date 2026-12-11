import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Field, hashes, and the note formulas of Privacy Pools v2

Every formula is written out with its source. Paths are relative to `packages/` of
`privacy-pools-v2-monorepo` at the pinned release:
`PV` = `contracts/src/contracts/PoolVault.sol`, `KS` = `contracts/src/contracts/Keystore.sol`,
`PL` = `contracts/src/libraries/ProofLibV2.sol`, `CN` = `contracts/src/utils/Constants.sol`,
`NCS` = `core-sdk/src/services/NoteComputationService.ts`,
`WPS` = `core-sdk/src/services/WitnessPreparationService.ts`.

Hashes are parameters (`Hashes`): Poseidon with one to four inputs. Nothing here computes
Poseidon. Keccak-derived values (the `context` of each proof) are field elements given from
outside.
-/

namespace PPStatement

/-! ## Field -/

/-- The BN254 scalar field order. `SNARK_SCALAR_FIELD` of zk-kit `lean-imt`, imported by
`PV:20` and `KS:15`. -/
def SNARK_SCALAR_FIELD : ℕ :=
  21888242871839275222246405745257275088548364400416034343698204186575808495617

instance : NeZero SNARK_SCALAR_FIELD := ⟨by unfold SNARK_SCALAR_FIELD; norm_num⟩

/-- Field elements. Every public signal is one (assumption K1). The integer meaning of `x` is
`x.val`, in `[0, r)`. -/
abbrev F := ZMod SNARK_SCALAR_FIELD

/-! ## Hashes -/

/-- The four Poseidon arities the system uses, as abstract functions. The SDK computes all of
them with one `poseidon(inputs)` of circomlibjs (`core-sdk/src/services/PoseidonHashService.ts:1,
57-73`); the contracts use `PoseidonT4` (three inputs) for state-tree and keystore leaves
(`PV:124,167,174,223`; `KS:209`) and the LeanIMT library's two-input hash for tree nodes. -/
structure Hashes where
  h1 : F → F
  h2 : F → F → F
  h3 : F → F → F → F
  h4 : F → F → F → F → F

variable (H : Hashes)

/-! ## Constants -/

/-- Domain tag of commitment leaves in the state tree. `CN:12-16`; the SDK's hex value
`0x0862…42d9` (`core-sdk/src/constant/WitnessPreparationService.ts:13-14`) is the same number. -/
def COMMITMENT_LEAF_TAG : F :=
  3791694183000795315792098099581407680958131641292811872617553086713867485913

/-- Domain tag of nullifier leaves in the state tree. `CN:18-22`. -/
def NULLIFIER_LEAF_TAG : F :=
  1480564842420020354887207755615370381236762558448265256256653429412951563031

/-- Authorization type "direct key". `CN:8-10`; SDK `AUTH_TYPE_DIRECT_KEY = 0x0`. -/
def AUTH_TYPE_DIRECT_KEY : F := 0

/-- Standard note metadata. SDK `METADATA_STANDARD = 0x0`
(`core-sdk/src/constant/WitnessPreparationService.ts:7`). -/
def METADATA_STANDARD : F := 0

/-! ## Note formulas -/

/-- Note address hash `Poseidon(ownerAddress, noteSecret)`. `NCS:69-71`. A note is addressed to
an account (an EVM address as a field element) by this hash. -/
def noteAddressHash (owner secret : F) : F := H.h2 owner secret

/-- Precommitment `Poseidon(noteAddressHash, tokenId, value, metadata)`. `NCS:76-78`. -/
def precommitment (addrHash token value md : F) : F := H.h4 addrHash token value md

/-- Deposit label `Poseidon(precommitment, depositSecret)`. `NCS:83-85`; used at deposit,
`core-sdk/src/services/poolSessions/PoolSessionDeposit.ts:333-339`. -/
def depositLabel (pre depositSecret : F) : F := H.h2 pre depositSecret

/-- Commitment `Poseidon(precommitment, label)`. `NCS:90-102`; `WPS:326-329`. -/
def commitmentOf (pre label : F) : F := H.h2 pre label

/-- The commitment of a note given by its opening: address hash, token, value, metadata,
label. -/
def noteCommitment (addrHash token value md label : F) : F :=
  commitmentOf H (precommitment H addrHash token value md) label

/-- Auth digest of a direct-key policy, `Poseidon(AUTH_TYPE_DIRECT_KEY, privateRevocableKey)`.
`NCS:107-109`; `CN:8-10`. -/
def authDigest (revocableKey : F) : F := H.h2 AUTH_TYPE_DIRECT_KEY revocableKey

/-- Nullifying key hash `Poseidon(privateNullifyingKey)`.
`core-sdk/src/services/poolSessions/PoolSessionKeystore.ts:605-608`; `WPS:331-339`. -/
def nullifyingKeyHash (nk : F) : F := H.h1 nk

/-- Keystore leaf `PoseidonT4(account, nullifyingKeyHash, authDigest)`. `KS:209` (registration),
`KS:111-112` (update); SDK `WPS:331-339`. -/
def keystoreLeaf (account nkHash digest : F) : F := H.h3 account nkHash digest

/-- Nullifier hash (spend identifier) `Poseidon(privateNullifyingKey, commitment)`. `NCS:114-116`;
`WPS:286-289`. The pool marks it spent (`PV:170-175,212-220`). -/
def nullifierHash (nk commitment : F) : F := H.h2 nk commitment

/-- Association-set leaf `Poseidon(label)`. `NCS:121-123`; `WPS:175,188`; the mock ASP builds its
leaves the same way (`mock-asp/src/core/AspState.ts:6,63`). -/
def labelHash (label : F) : F := H.h1 label

/-- State-tree leaf of a created commitment, `PoseidonT4(COMMITMENT_LEAF_TAG, commitment,
timestamp)`. `PV:124,167`; SDK `WPS:341-344`. -/
def commitmentLeaf (commitment timestamp : F) : F := H.h3 COMMITMENT_LEAF_TAG commitment timestamp

/-- State-tree leaf of a spent nullifier hash, `PoseidonT4(NULLIFIER_LEAF_TAG, nullifierHash,
timestamp)`. `PV:174,223`. -/
def nullifierLeaf (nh timestamp : F) : F := H.h3 NULLIFIER_LEAF_TAG nh timestamp

/-- The largest canonical EVM address plus one: token ids must be below it (`PL:89,166,221`). -/
def ADDRESS_BOUND : ℕ := 2 ^ 160

end PPStatement
