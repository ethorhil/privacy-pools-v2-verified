import Mathlib
import PPStatement.Imt

/-!
# `TreeAgree`: the contract's insertion builds the level-by-level tree

Proves `TreeAgree` (`Imt.lean`): for every non-empty leaf list `L`, inserting the leaves one
by one with `_insert` (`ref/InternalLeanIMT-2.0.1.sol:40-83`, modelled as `IMT.push`) gives the
root `imtRoot h2 L` of `Tree.lean` and the depth `imtDepth L.length`.

Proof outline. `lv h k L` is level `k` of the tree (`levelUp` applied `k` times). The invariant
`Inv` of `IMT.pushAll` says: `size = n`, `depth = clog 2 n`, and for `k ≤ depth` side node `k` is
`sideSpec`: the node of level `k` at position `2 * ((n - 1) / 2 ^ (k + 1))`, the left node of the
pair that holds the last leaf's ancestor. `climb_spec` follows the loop of `_insert` level by
level; it uses that appending a leaf leaves the full subtrees unchanged (`lv_append_getD`). At
`k = depth` the side node is the single node of the top level, which is `imtRoot`
(`imtRoot_eq_lv`).
-/

namespace PPStatement

section Levels

universe u
variable {α : Type u} (h : α → α → α)

/-- The `k`-th level of the tree on `l`: `levelUp` applied `k` times. -/
def lv (k : ℕ) (l : List α) : List α := (levelUp h)^[k] l

theorem lv_succ (k : ℕ) (l : List α) : lv h (k + 1) l = levelUp h (lv h k l) :=
  Function.iterate_succ_apply' _ _ _

theorem lv_succ' (k : ℕ) (l : List α) : lv h (k + 1) l = lv h k (levelUp h l) :=
  Function.iterate_succ_apply _ _ _

theorem levelUp_length : ∀ l : List α, (levelUp h l).length = (l.length + 1) / 2
  | a :: b :: rest => by
      simp only [levelUp, List.length_cons, levelUp_length rest]
      omega
  | [] => by simp [levelUp]
  | [_] => by simp [levelUp]

theorem levelUp_getD (z : α) : ∀ (l : List α) (j : ℕ), 2 * j < l.length →
    (levelUp h l).getD j z =
      if 2 * j + 1 < l.length then h (l.getD (2 * j) z) (l.getD (2 * j + 1) z)
      else l.getD (2 * j) z
  | a :: b :: rest, 0, _ => by simp [levelUp]
  | a :: b :: rest, j + 1, hj => by
      have := levelUp_getD z rest j (by simp at hj; omega)
      simp only [levelUp, List.getD_cons_succ, List.length_cons] at this ⊢
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, show 2 * j + 1 + 1 + 1 = 2 * j + 1 + 1 + 1 from rfl]
      simp only [List.getD_cons_succ, this]
      split_ifs <;> first | rfl | omega
  | [a], 0, _ => by simp [levelUp]
  | [a], j + 1, hj => by simp at hj
  | [], j, hj => by simp at hj

theorem lv_length (k m : ℕ) (l : List α) (hl : l.length = m + 1) :
    (lv h k l).length = m / 2 ^ k + 1 := by
  induction k with
  | zero => simp [lv, hl]
  | succ k ih =>
      rw [lv_succ, levelUp_length, ih, pow_succ, ← Nat.div_div_eq_div_mul]
      omega

theorem lv_succ_getD (z : α) (k j : ℕ) (l : List α) (hj : 2 * j < (lv h k l).length) :
    (lv h (k + 1) l).getD j z =
      if 2 * j + 1 < (lv h k l).length then
        h ((lv h k l).getD (2 * j) z) ((lv h k l).getD (2 * j + 1) z)
      else (lv h k l).getD (2 * j) z := by
  rw [lv_succ, levelUp_getD h z _ _ hj]

theorem div_pow_succ (n k : ℕ) : n / 2 ^ (k + 1) = n / 2 ^ k / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

theorem succ_div_le (m P : ℕ) (hP : 0 < P) : (m + 1) / P ≤ m / P + 1 := by
  calc (m + 1) / P ≤ (m + P) / P := Nat.div_le_div_right (by omega)
    _ = m / P + 1 := Nat.add_div_right m hP

/-- Appending a leaf does not change the nodes of level `k` whose subtrees were already full. -/
theorem lv_append_getD (z x : α) (L : List α) :
    ∀ k j, j < L.length / 2 ^ k → (lv h k (L ++ [x])).getD j z = (lv h k L).getD j z := by
  intro k
  induction k with
  | zero =>
      intro j hj
      simp only [lv, Function.iterate_zero, id, pow_zero, Nat.div_one] at hj ⊢
      exact List.getD_append _ _ _ _ hj
  | succ k ih =>
      intro j hj
      obtain ⟨m, hm⟩ : ∃ m, L.length = m + 1 := by
        rcases hL : L.length with _ | m
        · simp [hL] at hj
        · exact ⟨m, rfl⟩
      have hP : 0 < 2 ^ k := by positivity
      have h1 := lv_length h k m L hm
      have h2 := lv_length h k (m + 1) (L ++ [x]) (by simp [hm])
      have h3 := succ_div_le m (2 ^ k) hP
      rw [div_pow_succ, hm] at hj
      rw [lv_succ_getD h z k j _ (by omega), lv_succ_getD h z k j _ (by omega),
        ite_eq_left (by omega), ite_eq_left (by omega), ih (2 * j) (by rw [hm]; omega),
        ih (2 * j + 1) (by rw [hm]; omega)]

theorem imtRoot_levelUp (a b : α) (rest : List α) :
    imtRoot h (a :: b :: rest) = imtRoot h (levelUp h (a :: b :: rest)) := by
  rw [imtRoot]; rfl

/-- `imtRoot` is the single node of level `clog 2 n`. -/
theorem imtRoot_eq_lv (z : α) : ∀ (n : ℕ) (l : List α), l.length = n → l ≠ [] →
    imtRoot h l = some ((lv h (Nat.clog 2 n) l).getD 0 z) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl hne
    match l, hl, hne with
    | [a], hl, _ => subst hl; simp [lv, imtRoot]
    | a :: b :: rest, hl, _ =>
        have hlen := levelUp_length h (a :: b :: rest)
        simp only [List.length_cons] at hlen hl
        rw [imtRoot_levelUp, Nat.clog_of_two_le (by norm_num) (by omega), lv_succ',
          ih ((n + 2 - 1) / 2) (by omega) _ (by rw [hlen]; omega)]
        simp [levelUp]

end Levels

/-! ## The contract's insertion -/

section Insertion

variable (h2 : F → F → F)

/-- Side node `k` after the leaves `L` are inserted: the left node of the pair on level `k` that
holds the ancestor of the last leaf (the ancestor itself when it is a left child). -/
def sideSpec (L : List F) (k : ℕ) : F :=
  (lv h2 k L).getD (2 * ((L.length - 1) / 2 ^ (k + 1))) 0

/-- The invariant of `IMT.pushAll`. -/
def Inv (L : List F) (t : IMT) : Prop :=
  t.size = L.length ∧ t.depth = Nat.clog 2 L.length ∧
  ∀ k ≤ t.depth, L ≠ [] → t.sideNodes k = sideSpec h2 L k

theorem insertClimb_succ (i m : ℕ) (leaf : F) (side : ℕ → F) :
    insertClimb h2 i (m + 1) leaf side =
      if (i >>> m) % 2 = 1 then
        (h2 ((insertClimb h2 i m leaf side).2 m) (insertClimb h2 i m leaf side).1,
          (insertClimb h2 i m leaf side).2)
      else ((insertClimb h2 i m leaf side).1,
        Function.update (insertClimb h2 i m leaf side).2 m (insertClimb h2 i m leaf side).1) := by
  simp only [insertClimb, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem pred_div_div (n P : ℕ) (hP : 0 < P) (hodd : n / P % 2 = 1) :
    (n - 1) / P / 2 = n / P / 2 := by
  have h1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hodd
    · exact h
  have h2 := succ_div_le (n - 1) P hP
  have h3 : (n - 1) / P ≤ n / P := Nat.div_le_div_right (by omega)
  rw [show n - 1 + 1 = n by omega] at h2
  omega

/-- The climb of `_insert` for the leaf `x` at index `n = L.length`, after `m` levels: the
running node is the ancestor of `x` on level `m`, and the side nodes below `m` are updated. -/
theorem climb_spec (L : List F) (x : F) (side : ℕ → F) (d : ℕ)
    (hside : ∀ k ≤ d, L ≠ [] → side k = sideSpec h2 L k) :
    ∀ m, m ≤ d + 1 →
      (insertClimb h2 L.length m x side).1 =
          (lv h2 m (L ++ [x])).getD (L.length / 2 ^ m) 0 ∧
        ∀ k, (insertClimb h2 L.length m x side).2 k =
          if k < m then (lv h2 k (L ++ [x])).getD (2 * (L.length / 2 ^ (k + 1))) 0
          else side k := by
  intro m
  induction m with
  | zero =>
      intro _
      refine ⟨?_, fun k => by simp [insertClimb]⟩
      simp [insertClimb, lv, List.getD_eq_getElem?_getD]
  | succ m ih =>
      intro hm
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      set n := L.length with hn
      set acc := insertClimb h2 n m x side with hacc
      have hP : 0 < 2 ^ m := by positivity
      have hlen := lv_length h2 m n (L ++ [x]) (by simp [hn])
      set a := n / 2 ^ m with ha
      rw [insertClimb_succ, ← hacc, Nat.shiftRight_eq_div_pow, ← ha]
      have hdiv : n / 2 ^ (m + 1) = a / 2 := by rw [div_pow_succ]
      -- the left node of the pair at level `m`, if the new leaf's ancestor is a right child
      have hleft : a % 2 = 1 → acc.2 m = (lv h2 m (L ++ [x])).getD (2 * (a / 2)) 0 := by
        intro hodd
        have hL : L ≠ [] := by
          rintro rfl
          simp [hn, ha] at hodd
        rw [ih2 m, ite_eq_right (lt_irrefl m), hside m (by omega) hL, sideSpec, div_pow_succ,
          pred_div_div n _ hP hodd, ← ha,
          lv_append_getD h2 0 x L m _ (by rw [← hn, ← ha]; omega)]
      by_cases hb : a % 2 = 1
      · rw [ite_eq_left hb]
        refine ⟨?_, fun k => ?_⟩
        · rw [hdiv, lv_succ_getD h2 0 m _ _ (by omega),
            ite_eq_left (show 2 * (a / 2) + 1 < (lv h2 m (L ++ [x])).length by omega),
            hleft hb, ih1, show 2 * (a / 2) + 1 = a by omega]
        · rcases lt_trichotomy k m with hk | rfl | hk
          · rw [ih2 k, ite_eq_left hk, ite_eq_left (by omega)]
          · rw [hleft hb, ite_eq_left (by omega), hdiv]
          · rw [ih2 k, ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right hb]
        refine ⟨?_, fun k => ?_⟩
        · rw [hdiv, lv_succ_getD h2 0 m _ _ (by omega),
            ite_eq_right (show ¬ 2 * (a / 2) + 1 < (lv h2 m (L ++ [x])).length by omega),
            ih1, show 2 * (a / 2) = a by omega]
        · dsimp only
          by_cases hk : k = m
          · subst hk
            rw [Function.update_self, ih1, ite_eq_left (by omega), hdiv, show 2 * (a / 2) = a by omega]
          · rw [Function.update_of_ne hk, ih2 k]
            by_cases hk' : k < m
            · rw [ite_eq_left hk', ite_eq_left (by omega)]
            · rw [ite_eq_right hk', ite_eq_right (by omega)]

/-- The depth update of `_insert` (`ref/InternalLeanIMT-2.0.1.sol:57-61`) keeps `clog 2 size`. -/
theorem depth_step (n : ℕ) :
    (if 2 ^ Nat.clog 2 n < n + 1 then Nat.clog 2 n + 1 else Nat.clog 2 n) = Nat.clog 2 (n + 1) := by
  have hle := Nat.le_pow_clog (b := 2) one_lt_two n
  set d := Nat.clog 2 n
  have hpos : 0 < 2 ^ d := by positivity
  split_ifs with hc
  · apply le_antisymm
    · by_contra hlt
      have := (Nat.clog_le_iff_le_pow one_lt_two).1 (show Nat.clog 2 (n + 1) ≤ d by omega)
      omega
    · exact Nat.clog_le_of_le_pow (by rw [pow_succ]; omega)
  · exact le_antisymm (Nat.clog_mono_right 2 (by omega)) (Nat.clog_le_of_le_pow (by omega))

theorem inv_push (L : List F) (x : F) (t : IMT) (ht : Inv h2 L t) :
    Inv h2 (L ++ [x]) (t.push h2 x) := by
  obtain ⟨hs, hd, hside⟩ := ht
  have hlen : (L ++ [x]).length = L.length + 1 := by simp
  have hdepth : (t.push h2 x).depth = Nat.clog 2 (L.length + 1) := by
    simp only [IMT.push, hs, hd]
    exact depth_step L.length
  refine ⟨by simp [IMT.push, hs], by rw [hdepth, hlen], ?_⟩
  intro k hk _
  rw [hdepth] at hk
  set d' := Nat.clog 2 (L.length + 1) with hd'
  have hd'2 : (if 2 ^ t.depth < t.size + 1 then t.depth + 1 else t.depth) = d' := by
    rw [hs, hd]; exact depth_step L.length
  have hpow := Nat.le_pow_clog (b := 2) one_lt_two (L.length + 1)
  rw [← hd'] at hpow
  have hspec := climb_spec h2 L x t.sideNodes t.depth hside d'
    (by rw [← hd'2]; split_ifs <;> omega)
  simp only [IMT.push]
  rw [hd'2, hs]
  rw [sideSpec, hlen, Nat.add_sub_cancel]
  rcases Nat.lt_or_ge k d' with hk' | hk'
  · rw [Function.update_of_ne (by omega), hspec.2 k, ite_eq_left hk']
  · rw [show k = d' by omega]
    have h0 : L.length / 2 ^ d' = 0 := Nat.div_eq_of_lt (by omega)
    have h1 : L.length / 2 ^ (d' + 1) = 0 :=
      Nat.div_eq_of_lt (by rw [pow_succ]; omega)
    rw [Function.update_self, hspec.1, h0, h1]

theorem inv_pushAll (L : List F) : Inv h2 L (IMT.pushAll h2 L) := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨rfl, by simp [IMT.pushAll, IMT.empty], fun _ _ h => absurd rfl h⟩
  | append_singleton L x ih =>
      rw [IMT.pushAll, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact inv_push h2 L x _ ih

/-- The contract's insertion and the level-by-level tree agree. -/
theorem treeAgree (h2 : F → F → F) : TreeAgree h2 := by
  intro L hne
  obtain ⟨_, hd, hside⟩ := inv_pushAll h2 L
  refine ⟨?_, by rw [leanDepth, hd, imtDepth]⟩
  have hpos : 0 < L.length := List.length_pos_iff.2 hne
  have hpow := Nat.le_pow_clog (b := 2) one_lt_two L.length
  have h0 : (L.length - 1) / 2 ^ (Nat.clog 2 L.length + 1) = 0 :=
    Nat.div_eq_of_lt (by rw [pow_succ]; omega)
  rw [imtRoot_eq_lv h2 0 L.length L rfl hne, leanRoot, IMT.root,
    hside _ le_rfl hne, sideSpec, hd, h0]

end Insertion

end PPStatement
