import Mathlib
import PPStatement.Properties

/-!
# Test vectors from the sources, on the statement

Test vectors on this package's witnesses and its value clauses: T5 (`T5_Conservation`, per token), T6 (`T6_LabelFlow`, per token and
label) and T7 (`T7_LabelsInherited`).

Values come from the project's own tests. Hash outputs stay abstract: the one real Poseidon vector
in the sources (`PoseidonVector3`) is left to the proof side to evaluate; no hash implementation is
imported. The value clauses are evaluated on the multi-note scenarios of the contract tests, and T5
is shown to fail on the test the project expects to fail (F1).

Paths: `C:` is `packages/core-sdk/`, `T:` is `packages/contracts/test/`; a bare path is under
`packages/contracts/src/`.
-/

namespace PPStatement

variable (H : Hashes)

/-! ## Hash vectors (for the proof side to evaluate) -/

/-- The one real Poseidon vector of the sources: circomlibjs `poseidon([1, 2, 15])`
(`C:test/unit/services/PoseidonHashService.test.ts:23-24`). The contracts' `PoseidonT4` must give
the same. -/
def PoseidonVector3 : Prop :=
  H.h3 1 2 15 = 0x004ad22dd028590cc1e4c21d1aa5c62e8f628ff65cf14e91e6d23eecff31103d

/-- The SDK's hex commitment tag (`C:src/constant/WitnessPreparationService.ts:13-14`) is the
contract's decimal (`utils/Constants.sol:15-16`). -/
theorem commitmentTag_hex :
    COMMITMENT_LEAF_TAG = 0x086205d9d9e32ce53fc309585685ddb629e878ddd2dd04f575089c3a421342d9 :=
  rfl

/-- The SDK's hex points nullifier tag (`C:src/constant/Points.ts:17-18`) is the contract's
decimal (`utils/Constants.sol:21-22`). -/
theorem nullifierTag_hex :
    NULLIFIER_LEAF_TAG = 0x0345f8523330820ba63c70407f3bfd09321587cae07bd4f7d37d5049f9c51b17 :=
  rfl

/-! ## Values -/

/-- The native-asset sentinel address, as a number. `utils/Constants.sol:7`;
`C:src/constant/PoolSession.ts:4`. -/
def NATIVE_ASSET : ℕ := 0xEeeeeEeeeEeEeeEeEeEeeEEEeeeeEeeeeeeeEEeE

/-- `SAMPLE_VALUE = 1 ether`, `T:integration/IntegrationBase.t.sol:71`. -/
def SAMPLE_VALUE : ℕ := 10 ^ 18

/-- A whole number as a field element. -/
def fv (x : ℕ) : F := (x : F)

theorem fv_val {x : ℕ} (hx : x < SNARK_SCALAR_FIELD) : (fv x).val = x := by
  unfold fv; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]

theorem fv_val' (x : ℕ) (hx : x ≤ 2 * 10 ^ 18) : (fv x).val = x :=
  fv_val (by unfold SNARK_SCALAR_FIELD; omega)

/-- A spent note of the given token, value and label; secret, timestamp and paths from `b`. -/
def vIn (b : InputNote) (token value label : F) : InputNote :=
  { b with token := token, value := value, label := label }

/-- A created note of the given token, value and label. -/
def vOut (ah token value label : F) : OutputNote := ⟨ah, token, value, label⟩

/-- A transact witness with the given notes; owner, keys and keystore path abstract. -/
def vW {n m : ℕ} (o nk rk : F) (kp : List (Step F)) (ins : Fin n → InputNote)
    (outs : Fin m → OutputNote) : TransactWitness n m :=
  ⟨o, nk, rk, kp, ins, outs⟩

/-- T5's equation for one token. -/
def T5At {n m : ℕ} (w : TransactWitness n m) (amountOut tokenIdOut τ : F) : Prop :=
  w.inSum τ = w.outSum τ + (if tokenIdOut = τ then amountOut.val else 0)

/-! ## `test_transact_NxM` -/

/-- `T:integration/Transact.t.sol:234-262` (`test_transact_NxM`), the 2×3 transact: bob spends
the note alice sent him (2 ether, alice's deposit label `lA`) and his own deposit (2 ether, label
`lB`); outputs 1 ether to alice and to bob under `lA`, 1 ether to charlie under `lB`;
`amountOut` 1 ether; native token. The test expects success and pool balances 4 → 3 ether. -/
def nxmW (o nk rk : F) (kp : List (Step F)) (b1 b2 : InputNote) (a1 a2 a3 lA lB : F) :
    TransactWitness 2 3 :=
  vW o nk rk kp
    ![vIn b1 (fv NATIVE_ASSET) (fv (2 * SAMPLE_VALUE)) lA,
      vIn b2 (fv NATIVE_ASSET) (fv (2 * SAMPLE_VALUE)) lB]
    ![vOut a1 (fv NATIVE_ASSET) (fv SAMPLE_VALUE) lA, vOut a2 (fv NATIVE_ASSET) (fv SAMPLE_VALUE) lA,
      vOut a3 (fv NATIVE_ASSET) (fv SAMPLE_VALUE) lB]

/-- T5 holds on `test_transact_NxM`, for every token. -/
theorem nxm_T5 (o nk rk : F) (kp : List (Step F)) (b1 b2 : InputNote) (a1 a2 a3 lA lB τ : F) :
    T5At (nxmW o nk rk kp b1 b2 a1 a2 a3 lA lB) (fv SAMPLE_VALUE) (fv NATIVE_ASSET) τ := by
  have h1 := fv_val' SAMPLE_VALUE (by unfold SAMPLE_VALUE; omega)
  have h2 := fv_val' (2 * SAMPLE_VALUE) (by unfold SAMPLE_VALUE; omega)
  by_cases ht : fv NATIVE_ASSET = τ
  · simp [T5At, nxmW, vW, vIn, vOut, TransactWitness.inSum, TransactWitness.outSum,
      Fin.sum_univ_two, Fin.sum_univ_three, ht, h1, h2]
    omega
  · simp [T5At, nxmW, vW, vIn, vOut, TransactWitness.inSum, TransactWitness.outSum,
      Fin.sum_univ_two, Fin.sum_univ_three, ht]

/-- T6 holds on `test_transact_NxM`, for every token and label (also if the two deposit labels
are equal). -/
theorem nxm_T6 (o nk rk : F) (kp : List (Step F)) (b1 b2 : InputNote) (a1 a2 a3 lA lB : F)
    (τ ℓ : F) :
    (nxmW o nk rk kp b1 b2 a1 a2 a3 lA lB).outSumL τ ℓ ≤
      (nxmW o nk rk kp b1 b2 a1 a2 a3 lA lB).inSumL τ ℓ := by
  have h1 := fv_val' SAMPLE_VALUE (by unfold SAMPLE_VALUE; omega)
  have h2 := fv_val' (2 * SAMPLE_VALUE) (by unfold SAMPLE_VALUE; omega)
  by_cases ht : fv NATIVE_ASSET = τ <;> by_cases hA : lA = ℓ <;> by_cases hB : lB = ℓ <;>
    simp [nxmW, vW, vIn, vOut, TransactWitness.inSumL, TransactWitness.outSumL,
      Fin.sum_univ_two, Fin.sum_univ_three, ht, hA, hB, h1, h2] <;>
    omega

/-- T7 holds on `test_transact_NxM`: outputs 0 and 1 carry input 0's label, output 2 input 1's. -/
theorem nxm_T7 (o nk rk : F) (kp : List (Step F)) (b1 b2 : InputNote) (a1 a2 a3 lA lB : F) :
    ∀ j : Fin 3, ∃ i : Fin 2, ((nxmW o nk rk kp b1 b2 a1 a2 a3 lA lB).outputs j).label =
      ((nxmW o nk rk kp b1 b2 a1 a2 a3 lA lB).inputs i).label := by
  intro j
  fin_cases j
  · exact ⟨0, by simp [nxmW, vW, vIn, vOut]⟩
  · exact ⟨0, by simp [nxmW, vW, vIn, vOut]⟩
  · exact ⟨1, by simp [nxmW, vW, vIn, vOut]⟩

/-! ## `Verifiers.t.sol`, `N = 2, M = 1` -/

/-- `T:integration/Verifiers.t.sol:135-157` for `N = 2, M = 1`: two deposits of 1 ether (labels
`l0`, `l1`), one output of `1 ether / 2` under `l0`, `amountOut = 2 ether − 1 ether / 2`. The test
expects the proof to verify. -/
def v21W (o nk rk : F) (kp : List (Step F)) (b1 b2 : InputNote) (a tok l0 l1 : F) :
    TransactWitness 2 1 :=
  vW o nk rk kp ![vIn b1 tok (fv SAMPLE_VALUE) l0, vIn b2 tok (fv SAMPLE_VALUE) l1]
    ![vOut a tok (fv (SAMPLE_VALUE / 2)) l0]

theorem v21_T5 (o nk rk : F) (kp : List (Step F)) (b1 b2 : InputNote) (a tok l0 l1 τ : F) :
    T5At (v21W o nk rk kp b1 b2 a tok l0 l1) (fv (2 * SAMPLE_VALUE - SAMPLE_VALUE / 2)) tok τ := by
  have h1 := fv_val' SAMPLE_VALUE (by unfold SAMPLE_VALUE; omega)
  have h2 := fv_val' (SAMPLE_VALUE / 2) (by unfold SAMPLE_VALUE; omega)
  have h3 := fv_val' (2 * SAMPLE_VALUE - SAMPLE_VALUE / 2) (by unfold SAMPLE_VALUE; omega)
  by_cases ht : tok = τ
  · simp [T5At, v21W, vW, vIn, vOut, TransactWitness.inSum, TransactWitness.outSum,
      Fin.sum_univ_two, ht, h1, h2, h3]
    unfold SAMPLE_VALUE; omega
  · simp [T5At, v21W, vW, vIn, vOut, TransactWitness.inSum, TransactWitness.outSum,
      Fin.sum_univ_two, ht]

theorem v21_T6 (o nk rk : F) (kp : List (Step F)) (b1 b2 : InputNote) (a tok l0 l1 : F)
    (τ ℓ : F) :
    (v21W o nk rk kp b1 b2 a tok l0 l1).outSumL τ ℓ ≤
      (v21W o nk rk kp b1 b2 a tok l0 l1).inSumL τ ℓ := by
  have h1 := fv_val' SAMPLE_VALUE (by unfold SAMPLE_VALUE; omega)
  have h2 := fv_val' (SAMPLE_VALUE / 2) (by unfold SAMPLE_VALUE; omega)
  by_cases ht : tok = τ <;> by_cases hA : l0 = ℓ <;> by_cases hB : l1 = ℓ <;>
    simp [v21W, vW, vIn, vOut, TransactWitness.inSumL, TransactWitness.outSumL,
      Fin.sum_univ_two, ht, hA, hB, h1, h2] <;>
    omega

theorem v21_T7 (o nk rk : F) (kp : List (Step F)) (b1 b2 : InputNote) (a tok l0 l1 : F) :
    ∀ j : Fin 1, ∃ i : Fin 2, ((v21W o nk rk kp b1 b2 a tok l0 l1).outputs j).label =
      ((v21W o nk rk kp b1 b2 a tok l0 l1).inputs i).label := by
  intro j
  fin_cases j
  exact ⟨0, by simp [v21W, vW, vIn, vOut]⟩

/-! ## F1: a transact the project expects to fail -/

/-- `T:integration/Transact.t.sol:80-92` (F1): a 1×1 transact spending a 1-ether note, output
value 0, `amountOut = 1 ether + 1` of the note's token. The test expects proof generation to fail.
T5 fails for it, for any witness with these values. -/
theorem f1_not_T5 (o nk rk : F) (kp : List (Step F)) (b : InputNote) (a tok : F) :
    ¬ T5At (vW (n := 1) (m := 1) o nk rk kp ![vIn b tok (fv SAMPLE_VALUE) b.label]
        ![vOut a tok 0 b.label]) (fv (SAMPLE_VALUE + 1)) tok tok := by
  have h1 := fv_val' SAMPLE_VALUE (by unfold SAMPLE_VALUE; omega)
  have h2 := fv_val' (SAMPLE_VALUE + 1) (by unfold SAMPLE_VALUE; omega)
  simp [T5At, vW, vIn, vOut, TransactWitness.inSum, TransactWitness.outSum, h1, h2]

/-! ## Signal order -/

/-- Ragequit signal order as the test helpers read it back (`T:helpers/TestUtils.sol:23-51`):
`[nullifierHash, commitment, keystoreRoot, owner, value, tokenId, label]`. -/
example (s : Fin 7 → F) : (RagequitPublic.ofSignals s).value = s 4 ∧
    (RagequitPublic.ofSignals s).owner = s 3 := ⟨rfl, rfl⟩

/-- Transact signal order for `1×1` (`C:src/services/poolSessions/TransactOrchestrator.ts:859-893`:
state root at 2, keystore root at 3, context at 7). -/
example (s : Fin 8 → F) :
    let p := TransactPublic.ofSignals 1 1 s
    p.nullifierHashes 0 = s 0 ∧ p.outputCommitments 0 = s 1 ∧ p.stateRoot = s 2 ∧
      p.keystoreRoot = s 3 ∧ p.context = s 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end PPStatement
