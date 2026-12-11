import PP.Main

/-!
# Merkle paths: the copy's `BinaryMerkleRoot` against the statement's `climb`

`PP.BinaryMerkleRoot.Spec` says the template's output is `nodeAt leaf siblings bits depth.val`
(when `depth.val ≤ MAX`). The statement speaks of `PPStatement.climb H.h2 leaf path`. `pathOf`
(`PP/Main.lean`) reads the template's inputs as a path; these lemmas connect the two:

* `nodeAt_eq_climb`: the template's node after `depth` levels is the statement's climb along the
  path read by `pathOf` (soundness direction: T1 to T3, R1).
* `pathOf_realizable`: every statement path of length at most `MAX` is `pathOf` of some
  template inputs with that length as depth and an index below `2^MAX` (completeness: T10, R4).
-/

namespace PP.Top

open PP.Main
open Specs.Poseidon (BN254_PRIME)

/-- A filtered fold of hashing steps is the statement's `climb` along the filtered steps. -/
theorem foldl_climb {α : Type} (h : α → α → α) {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (st : Fin n → PPStatement.Step α) (x : α) :
    Fin.foldl n (fun node i =>
        if p i then h ((st i).pair node).1 ((st i).pair node).2 else node) x =
      PPStatement.climb h x ((List.finRange n).filterMap fun i => if p i then some (st i) else none) := by
  induction n generalizing x with
  | zero => simp [Fin.foldl_zero, List.finRange_zero, PPStatement.climb]
  | succ n ih =>
    rw [Fin.foldl_succ, List.finRange_succ, List.filterMap_cons, List.filterMap_map]
    by_cases hp : p 0
    · simp only [hp, ↓reduceIte, PPStatement.climb, Function.comp_def]
      exact ih (fun i => p i.succ) (fun i => st i.succ) _
    · simp only [hp, ↓reduceIte, Function.comp_def]
      exact ih (fun i => p i.succ) (fun i => st i.succ) _

/-- Reading a list through `getElem?` over `finRange d` gives the list back. -/
theorem filterMap_finRange_getElem? {α : Type} :
    ∀ (d : ℕ) (l : List α), l.length ≤ d →
      (List.finRange d).filterMap (fun i => l[i.val]?) = l
  | 0, l, hl => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp
  | d + 1, [], _ => by
    rw [List.filterMap_eq_nil_iff]; intro a _; simp
  | d + 1, a :: rest, hl => by
    rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
    simp only [Fin.val_zero, List.getElem?_cons_zero, Function.comp_def, Fin.val_succ,
      List.getElem?_cons_succ]
    rw [filterMap_finRange_getElem? d rest (by simp at hl; omega)]

/-- The index of a path: bit `i` is 0 when step `i` has the node on the left. -/
def pathIndex : List (PPStatement.Step PPStatement.F) → ℕ
  | [] => 0
  | st :: rest => Nat.bit (!st.isLeft) (pathIndex rest)

theorem pathIndex_lt : ∀ l : List (PPStatement.Step PPStatement.F), pathIndex l < 2^l.length
  | [] => by simp [pathIndex]
  | st :: rest => by
    have := pathIndex_lt rest
    simp only [pathIndex, Nat.bit_val, List.length_cons, pow_succ]
    cases (!st.isLeft) <;> simp <;> omega

theorem pathIndex_testBit : ∀ (l : List (PPStatement.Step PPStatement.F)) (i : ℕ)
    (hi : i < l.length), (pathIndex l).testBit i = !(l[i].isLeft)
  | [], i, hi => by simp at hi
  | st :: rest, 0, _ => by simp [pathIndex]
  | st :: rest, i + 1, hi => by
    simp only [pathIndex, Nat.testBit_bit_succ, List.getElem_cons_succ]
    exact pathIndex_testBit rest i (by simp at hi; omega)

theorem nodeAt_eq_climb {d : ℕ} (leaf : F) (siblings : Vector F d) (index depth : F)
    (_hd : depth.val ≤ d) :
    PP.BinaryMerkleRoot.nodeAt leaf siblings (Utils.Bits.fieldToBits d index) depth.val =
      PPStatement.climb H.h2 leaf (pathOf siblings index depth) := by
  let bits := Utils.Bits.fieldToBits d index
  let st : Fin d → PPStatement.Step PPStatement.F := fun i => ⟨siblings[i], decide (bits[i] = 0)⟩
  have hfold : (fun (node : F) (i : Fin d) =>
      if i.val < depth.val then PP.BinaryMerkleRoot.levelSpec node siblings[i] bits[i] else node) =
      (fun node i => if i.val < depth.val then
        H.h2 ((st i).pair node).1 ((st i).pair node).2 else node) := by
    funext node i
    by_cases hi : i.val < depth.val
    · simp only [hi, ↓reduceIte]
      unfold PP.BinaryMerkleRoot.levelSpec PPStatement.Step.pair
      by_cases hb : bits[i] = 0
      · simp only [st, hb, decide_true, ↓reduceIte]; rfl
      · simp only [st, hb, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [hi, ↓reduceIte]
  exact (congrArg (fun f => Fin.foldl d f leaf) hfold).trans
    (foldl_climb H.h2 (fun i : Fin d => i.val < depth.val) st leaf)

theorem pathOf_realizable {d : ℕ} (hn : 2^d < BN254_PRIME)
    (path : List (PPStatement.Step PPStatement.F)) (hp : path.length ≤ d) :
    ∃ (siblings : Vector F d) (index depth : F),
      pathOf siblings index depth = path ∧ depth.val = path.length ∧ index.val < 2^d := by
  have hdp : d < BN254_PRIME := lt_trans Nat.lt_two_pow_self hn
  have hidx : pathIndex path < 2^d :=
    lt_of_lt_of_le (pathIndex_lt path) (Nat.pow_le_pow_right (by norm_num) hp)
  have hdepth : ((path.length : ℕ) : F).val = path.length := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hindex : ((pathIndex path : ℕ) : F).val = pathIndex path := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine ⟨Vector.ofFn fun i : Fin d =>
      if h : i.val < path.length then path[i.val].sibling else 0,
    ((pathIndex path : ℕ) : F), ((path.length : ℕ) : F), ?_, hdepth, by rw [hindex]; exact hidx⟩
  unfold pathOf
  refine Eq.trans ?_ (filterMap_finRange_getElem? d path hp)
  apply List.filterMap_congr
  intro i _
  rw [hdepth]
  by_cases hi : i.val < path.length
  · simp only [hi, ↓reduceIte, List.getElem?_eq_getElem hi, Option.some.injEq]
    have hA : (Vector.ofFn (fun i : Fin d =>
        if h : i.val < path.length then path[i.val].sibling else (0 : F)))[i] =
        path[i.val].sibling := by
      simp [hi]
    have hbit : (Utils.Bits.fieldToBits d ((pathIndex path : ℕ) : F))[i] =
        (((if (pathIndex path).testBit i.val then 1 else 0 : ℕ) : ℕ) : F) := by
      simp only [Utils.Bits.fieldToBits, Utils.Bits.toBits, Fin.getElem_fin, Vector.getElem_map,
        Vector.getElem_mapRange, hindex]
    have hB : decide ((Utils.Bits.fieldToBits d ((pathIndex path : ℕ) : F))[i] = 0) =
        path[i.val].isLeft := by
      simp only [hbit, pathIndex_testBit path i.val hi]
      cases path[i.val].isLeft <;> simp
    exact congrArg₂ PPStatement.Step.mk hA hB
  · simp only [hi, ↓reduceIte]
    rw [List.getElem?_eq_none (by omega)]

end PP.Top
