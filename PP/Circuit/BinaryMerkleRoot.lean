import Clean.Circomlib.Poseidon
import Clean.Circomlib.Bitify
import Clean.Circomlib.Comparators
import Clean.Circomlib.Mux1
import PP.Circuit.Field

/-!
# BinaryMerkleRoot, copied from zk-kit

Source: `@zk-kit/binary-merkle-root.circom` 2.0.0, `src/binary-merkle-root.circom` (npm tarball
sha512 `YaOmt1tq…dtH0uQ==`, equal to the integrity in the monorepo's `pnpm-lock.yaml` at
`1ee57b03`). Line-by-line map: `docs/mirror-map.md`.

```
template BinaryMerkleRoot(MAX_DEPTH) {
    signal input leaf, depth, index, siblings[MAX_DEPTH];

    signal output out;

    signal nodes[MAX_DEPTH + 1];
    nodes[0] <== leaf;

    signal roots[MAX_DEPTH];
    var root = 0;

    signal indices[MAX_DEPTH] <== Num2Bits(MAX_DEPTH)(index);

    for (var i = 0; i < MAX_DEPTH; i++) {
        var isDepth = IsEqual()([depth, i]);

        roots[i] <== isDepth * nodes[i];

        root += roots[i];

        var c[2][2] = [ [nodes[i], siblings[i]], [siblings[i], nodes[i]] ];
        var childNodes[2] = MultiMux1(2)(c, indices[i]);

        nodes[i + 1] <== Poseidon(2)(childNodes);
    }

    var isDepth = IsEqual()([depth, MAX_DEPTH]);

    out <== root + isDepth * nodes[MAX_DEPTH];
}
```

Conventions as in `PP/Circuit/NoteCommitment.lean`. `nodes[0] <== leaf` and
`nodes[i + 1] <== Poseidon(2)(...)` are signal-to-signal assignments: `nodes[i]` is the
expression it is assigned from. `roots[i]` and `out` are assigned from products, so each is a new
witness with its constraint. `root` is a Circom `var`: the expression `roots[0] + ... + roots[i]`,
carried through the loop next to `nodes[i]`.
-/

namespace PP.BinaryMerkleRoot

open Specs.Poseidon (F BN254_PRIME)
open Specs.PoseidonOptimized (params_t3 poseidon)

structure Inputs (MAX_DEPTH : ℕ) (F : Type) where
  leaf : F
  depth : F
  index : F
  siblings : Vector F MAX_DEPTH
deriving ProvableStruct

/-- One loop iteration `i`. The state is `(nodes[i], root)`; the result is `(nodes[i + 1], root)`
with `roots[i]` added to `root`. -/
def level {MAX_DEPTH : ℕ} (depth : Expression F) (siblings indices : Vector (Expression F) MAX_DEPTH)
    (state : Expression F × Expression F) (i : Fin MAX_DEPTH) :
    Circuit F (Expression F × Expression F) := do
  let (node, root) := state
  let isDepth ← Circomlib.IsEqual.circuit (depth, .const (i.val : F))
  let roots_i <== isDepth * node
  let root := root + roots_i
  let childNodes ← Circomlib.MultiMux1.circuit 2
    { c := #v[(node, siblings[i]), (siblings[i], node)], s := indices[i] }
  let next ← Circomlib.Poseidon.Poseidon2.circuit childNodes
  return (next, root)

def main (MAX_DEPTH : ℕ) (hn : 2^MAX_DEPTH < BN254_PRIME) (input : Var (Inputs MAX_DEPTH) F) :
    Circuit F (Expression F) := do
  let indices ← Circomlib.Num2Bits.circuit MAX_DEPTH hn input.index
  let (nodeLast, root) ← Circuit.foldlRange MAX_DEPTH (input.leaf, 0)
    (level input.depth input.siblings indices)
    ⟨501, by
      intro pair n
      simp only [circuit_norm, level, Circomlib.IsEqual.circuit,
        Circomlib.MultiMux1.circuit, Circomlib.Poseidon.Poseidon2.circuit, Circomlib.Poseidon.circuit]
      rfl⟩
  let isDepth ← Circomlib.IsEqual.circuit (input.depth, .const (MAX_DEPTH : F))
  let out <== root + isDepth * nodeLast
  return out

/-! ## What the template computes

Written from the template's comment and its loop: the path bits are the low `MAX_DEPTH` bits of
`index`; at level `i` the node is hashed with `siblings[i]`, the node on the left when bit `i` is
0; the output is the node reached after `depth` levels when `depth ≤ MAX_DEPTH`, and 0 otherwise
(the comment: "will successfully verify `out = 0` for `depth > MAX_DEPTH`"). -/

/-- One level: the node on the left when the bit is 0. -/
def levelSpec (node sibling bit : F) : F :=
  if bit = 0 then poseidon params_t3 #v[node, sibling] else poseidon params_t3 #v[sibling, node]

/-- The node reached from `leaf` after the first `k` levels (all `n` levels if `k ≥ n`). -/
def nodeAt {n : ℕ} (leaf : F) (siblings bits : Vector F n) (k : ℕ) : F :=
  Fin.foldl n (fun node i => if i.val < k then levelSpec node siblings[i] bits[i] else node) leaf

def Spec (MAX_DEPTH : ℕ) (input : Inputs MAX_DEPTH F) (out : F) : Prop :=
  input.index.val < 2^MAX_DEPTH ∧
  out = if input.depth.val ≤ MAX_DEPTH then
      nodeAt input.leaf input.siblings (Utils.Bits.fieldToBits MAX_DEPTH input.index) input.depth.val
    else 0

/-- What an honest prover supplies: the index fits in `MAX_DEPTH` bits (Num2Bits). -/
def ProverAssumptions (MAX_DEPTH : ℕ) (input : Inputs MAX_DEPTH F) : Prop :=
  input.index.val < 2^MAX_DEPTH

instance elaborated (MAX_DEPTH : ℕ) (hn : 2^MAX_DEPTH < BN254_PRIME) :
    ElaboratedCircuit F (Inputs MAX_DEPTH) field (main MAX_DEPTH hn) := by
  elaborate_circuit


theorem level_output (m k : ℕ) (d : Expression F) (s ind : Vector (Expression F) m)
    (st : Expression F × Expression F) (i : Fin m) :
    (level d s ind st i).output k = (var ⟨k + 500⟩, st.2 + var ⟨k + 2⟩) := by
  simp only [circuit_norm, level, Circomlib.IsEqual.circuit, Circomlib.MultiMux1.circuit,
    Circomlib.Poseidon.Poseidon2.circuit, Circomlib.Poseidon.circuit,
    show params_t3.nPartial = 57 from rfl]
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_assoc, show 0 < 57 from by norm_num, ite_true]

theorem level_localLength (m k : ℕ) (d : Expression F) (s ind : Vector (Expression F) m)
    (st : Expression F × Expression F) (i : Fin m) :
    Operations.localLength (level d s ind st i k).2 = 501 := by
  show (level d s ind st i).localLength k = 501
  simp only [circuit_norm, level, Circomlib.IsEqual.circuit, Circomlib.MultiMux1.circuit,
    Circomlib.Poseidon.Poseidon2.circuit, Circomlib.Poseidon.circuit,
    show params_t3.nPartial = 57 from rfl]
  simp only [Nat.reduceMul, Nat.reduceAdd, show 0 < 57 from by norm_num, ite_true]

theorem level_soundness (env : Environment F) (m k : ℕ) (d : Expression F)
    (s ind : Vector (Expression F) m) (st : Expression F × Expression F) (i : Fin m)
    (hb : IsBool (ind[i].eval env))
    (h : Operations.forAllNoOffset
            { assert := fun e => Expression.eval env e = 0, lookup := fun l => l.Soundness env,
              interact := fun i => i.Guarantees env, subcircuit := fun {m} s => s.Assumptions env → s.Spec env }
            (level d s ind st i k).2) :
    (env.get (k + 500) = levelSpec (st.1.eval env) (s[i].eval env) (ind[i].eval env) ∧
      env.get (k + 2) = (if d.eval env = (i.val : F) then 1 else 0) * st.1.eval env) ∧
    Operations.forAllNoOffset
        { interact := fun i => i.Requirements env,
          subcircuit := fun {m} s => s.channelsWithRequirements = [] ∨ s.Assumptions env }
        (level d s ind st i k).2 := by
  simp only [circuit_norm, level, Circomlib.IsEqual.circuit, Circomlib.MultiMux1.circuit,
    Circomlib.Poseidon.Poseidon2.circuit, Circomlib.Poseidon.circuit, Circomlib.Poseidon.Spec,
    show params_t3.nPartial = 57 from rfl] at h hb ⊢
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_assoc, show 0 < 57 from by norm_num, ite_true] at h ⊢
  obtain ⟨h1, h2, h_mux, h_pos⟩ := h
  have e0 := h_mux hb 0 (by norm_num)
  have e1 := h_mux hb 1 (by norm_num)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at e0 e1
  refine ⟨?_, by rw [h2, h1]⟩
  unfold levelSpec
  split_ifs with hb0
  · simp only [hb0, ↓reduceIte] at e0 e1
    refine h_pos.trans (congrArg (poseidon params_t3) ?_)
    ext j hj
    match j, hj with
    | 0, _ => simpa [Vector.getElem_mapRange] using e0
    | 1, _ => simpa [Vector.getElem_mapRange] using e1
  · simp only [hb0, ↓reduceIte] at e0 e1
    refine h_pos.trans (congrArg (poseidon params_t3) ?_)
    ext j hj
    match j, hj with
    | 0, _ => simpa [Vector.getElem_mapRange] using e0
    | 1, _ => simpa [Vector.getElem_mapRange] using e1

theorem level_output' (m k : ℕ) (d : Expression F) (s ind : Vector (Expression F) m)
    (st : Expression F × Expression F) (i : Fin m) :
    (level d s ind st i k).1 = (var ⟨k + 500⟩, st.2 + var ⟨k + 2⟩) :=
  level_output m k d s ind st i

theorem poseidon_localLength (x : Var (fields (3 - 1)) F) :
    ElaboratedCircuit.localLength (Circomlib.Poseidon.circuit params_t3).main
      (self := (Circomlib.Poseidon.circuit params_t3).elaborated) x = 496 := by
  have h := level_localLength 1 0 0 #v[0] #v[0] (0, 0) 0
  simp only [circuit_norm, level, Circomlib.IsEqual.circuit, Circomlib.MultiMux1.circuit,
    Circomlib.Poseidon.Poseidon2.circuit] at h
  have e : ElaboratedCircuit.localLength (Circomlib.Poseidon.circuit params_t3).main
      (self := (Circomlib.Poseidon.circuit params_t3).elaborated) x =
      (Circomlib.Poseidon.circuit params_t3).localLength
        (Vector.mapRange 2 fun i => var { index := 3 + i }) := rfl
  omega

theorem foldl_pair_fst {n : ℕ} (a b : Fin n → Expression F) (init : Expression F × Expression F) :
    (Fin.foldl n (fun acc i => (a i, acc.2 + b i)) init).1 =
      if h : n = 0 then init.1 else a ⟨n - 1, by omega⟩ := by
  cases n with
  | zero => simp
  | succ n => rw [Fin.foldl_succ_last]; simp [Fin.last]

theorem foldl_pair_snd (env : Environment F) {n : ℕ} (a b : Fin n → Expression F)
    (init : Expression F × Expression F) :
    Expression.eval env (Fin.foldl n (fun acc i => (a i, acc.2 + b i)) init).2 =
      init.2.eval env + ∑ i : Fin n, (b i).eval env := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    have := ih (fun i => a i.castSucc) (fun i => b i.castSucc)
    simp only [circuit_norm] at this ⊢
    rw [this, add_assoc]

theorem foldlAcc_level (m base : ℕ) (d : Expression F) (s ind : Vector (Expression F) m)
    (init : Expression F × Expression F) (i : Fin m) :
    Circuit.FoldlM.foldlAcc base (Vector.finRange m) (level d s ind) init i =
      Fin.foldl i (fun acc j => ((var ⟨base + j * 501 + 500⟩ : Expression F),
        acc.2 + var ⟨base + j * 501 + 2⟩)) init := by
  have hl : ∀ (st : Expression F × Expression F) (j : Fin m), (level d s ind st j).localLength = 501 :=
    fun st j => level_localLength m 0 d s ind st j
  simp only [Circuit.FoldlM.foldlAcc, hl, level_output]

theorem foldl_of_step {α : Type} {n : ℕ} (x : ℕ → α) (f : α → Fin n → α)
    (h : ∀ i : Fin n, x (i.val + 1) = f (x i.val) i) : x n = Fin.foldl n f (x 0) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h0 : x 1 = f (x 0) 0 := by simpa using h 0
    rw [Fin.foldl_succ, ← h0]
    exact ih (fun k => x (k + 1)) (fun y i => f y i.succ) (fun i => h i.succ)

theorem nodeAt_eq {n : ℕ} (leaf : F) (sib bits : Vector F n) (N : ℕ → F) (h0 : N 0 = leaf)
    (hN : ∀ i : Fin n, N (i.val + 1) = levelSpec (N i.val) sib[i] bits[i]) (k : ℕ) (hk : k ≤ n) :
    nodeAt leaf sib bits k = N k := by
  unfold nodeAt
  have := foldl_of_step (fun j => N (min j k))
    (fun node (i : Fin n) => if i.val < k then levelSpec node sib[i] bits[i] else node) (by
      intro i
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceIte]
        rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
        exact hN i
      · simp only [hi, ↓reduceIte]
        rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)])
  simp only [Nat.min_eq_right hk, Nat.zero_min, h0] at this
  exact this.symm

theorem select_sum (n : ℕ) (hn : n < BN254_PRIME) (dep : F) (N : ℕ → F) :
    (∑ i : Fin n, (if dep = ((i.val : ℕ) : F) then 1 else 0) * N i.val) +
      (if dep = (n : F) then 1 else 0) * N n =
      if dep.val ≤ n then N dep.val else 0 := by
  have key : ∀ j ≤ n, (dep = (j : F)) ↔ dep.val = j := by
    intro j hj
    constructor
    · intro h
      rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    · intro h
      rw [← h, ZMod.natCast_zmod_val]
  have hterm : ∀ j ≤ n, (if dep = (j : F) then (1 : F) else 0) * N j =
      if dep.val = j then N j else 0 := by
    intro j hj
    by_cases h : dep.val = j
    · simp only [show (dep = (j : F)) = True from eq_true ((key j hj).2 h),
        show (dep.val = j) = True from eq_true h, ite_true, one_mul]
    · simp only [show (dep = (j : F)) = False from eq_false (fun h' => h ((key j hj).1 h')),
        show (dep.val = j) = False from eq_false h, ite_false, zero_mul]
  rw [Finset.sum_congr rfl (fun (i : Fin n) _ => hterm i.val (by omega)), hterm n le_rfl]
  have hc : ∑ i : Fin (n + 1), (if dep.val = i.val then N i.val else 0) =
      (∑ i : Fin n, if dep.val = i.val then N i.val else 0) + if dep.val = n then N n else 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
  rw [← hc]
  rw [Fin.sum_univ_eq_sum_range (fun i => if dep.val = i then N i else 0) (n + 1)]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem soundness (MAX_DEPTH : ℕ) (hn : 2^MAX_DEPTH < BN254_PRIME) :
    GeneralFormalCircuit.Soundness F (Input := Inputs MAX_DEPTH) (Output := field)
      (main MAX_DEPTH hn) (fun _ _ => True)
      (fun input output _ => Spec MAX_DEPTH input output) := by
  circuit_proof_start [Circomlib.Num2Bits.circuit, Circomlib.IsEqual.circuit]
  simp only [level_localLength, poseidon_localLength, Nat.reduceAdd, level_output'] at h_holds ⊢
  obtain ⟨⟨h_range, h_bits⟩, h_levels, h_isd, h_out⟩ := h_holds
  obtain ⟨h_leaf, h_depth, -, h_sib⟩ := h_input
  have hif : (if h : 0 < MAX_DEPTH then MAX_DEPTH * 501 else 0) = MAX_DEPTH * 501 := by
    split <;> omega
  have hif' : (if 0 < MAX_DEPTH then MAX_DEPTH * 501 else 0) = MAX_DEPTH * 501 := by
    split <;> omega
  simp only [hif] at h_isd h_out
  simp only [hif']
  have hbit : ∀ i : Fin MAX_DEPTH,
      Expression.eval env (Vector.mapRange MAX_DEPTH fun i => var (F := F) ⟨i₀ + i⟩)[i] =
        (Utils.Bits.fieldToBits MAX_DEPTH input_index)[i] := by
    intro i
    rw [← h_bits]
    simp [circuit_norm, Vector.getElem_mapRange]
  have hstep := fun i : Fin MAX_DEPTH => level_soundness env MAX_DEPTH (i₀ + MAX_DEPTH + i * 501)
    input_var_depth input_var_siblings _ _ i
    (by rw [hbit i]; exact Utils.Bits.fieldToBits_bits i i.isLt) (h_levels i)
  refine ⟨⟨h_range, ?_⟩, fun i => (hstep i).2⟩
  let N : ℕ → F := fun j => Expression.eval env
    (if j = 0 then input_var_leaf else var ⟨i₀ + MAX_DEPTH + (j - 1) * 501 + 500⟩)
  have hacc : ∀ i : Fin MAX_DEPTH, Expression.eval env (Circuit.FoldlM.foldlAcc (i₀ + MAX_DEPTH)
      (Vector.finRange MAX_DEPTH) (level input_var_depth input_var_siblings
        (Vector.mapRange MAX_DEPTH fun i => var { index := i₀ + i })) (input_var_leaf, 0) i).1 =
      N i := by
    intro i
    rw [foldlAcc_level, foldl_pair_fst]
    by_cases h0 : i.val = 0
    · simp [N, h0]
    · simp [N, h0]
  have hsib : ∀ i : Fin MAX_DEPTH, Expression.eval env input_var_siblings[i] = input_siblings[i] := by
    intro i
    rw [← h_sib]
    simp [circuit_norm]
  have hN : ∀ i : Fin MAX_DEPTH, N (i.val + 1) =
      levelSpec (N i.val) input_siblings[i] (Utils.Bits.fieldToBits MAX_DEPTH input_index)[i] := by
    intro i
    have h1 := (hstep i).1.1
    rw [hacc i, hsib i, hbit i] at h1
    simp only [N, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact h1
  have hR : ∀ i : Fin MAX_DEPTH, env.get (i₀ + MAX_DEPTH + i * 501 + 2) =
      (if input_depth = ((i.val : ℕ) : F) then 1 else 0) * N i.val := by
    intro i
    have h2 := (hstep i).1.2
    rw [hacc i, h_depth] at h2
    exact h2
  have hfst : Expression.eval env (Fin.foldl MAX_DEPTH (fun acc i =>
      ((var ⟨i₀ + MAX_DEPTH + i * 501 + 500⟩ : Expression F),
        acc.2 + var ⟨i₀ + MAX_DEPTH + i * 501 + 2⟩)) (input_var_leaf, (0 : Expression F))).1 = N MAX_DEPTH := by
    rw [foldl_pair_fst]
    by_cases h0 : MAX_DEPTH = 0
    · simp [N, h0]
    · simp [N, h0]
  have hsum : ∑ i : Fin MAX_DEPTH, Expression.eval env (var (F := F) ⟨i₀ + MAX_DEPTH + i * 501 + 2⟩) =
      ∑ i : Fin MAX_DEPTH, (if input_depth = ((i.val : ℕ) : F) then 1 else 0) * N i.val :=
    Finset.sum_congr rfl (fun i _ => hR i)
  rw [hfst, foldl_pair_snd, hsum, h_isd] at h_out
  have h0 : N 0 = input_leaf := by simp [N, h_leaf]
  rw [h_out]
  simp only [circuit_norm, zero_add]
  rw [select_sum MAX_DEPTH (lt_trans Nat.lt_two_pow_self hn)]
  split_ifs with hd
  · rw [nodeAt_eq input_leaf input_siblings _ N h0 hN _ hd]
  · rfl

theorem level_completeness (env : ProverEnvironment F) (m k : ℕ) (d : Expression F)
    (s ind : Vector (Expression F) m) (st : Expression F × Expression F) (i : Fin m)
    (hb : IsBool (ind[i].eval env.toEnvironment))
    (h : env.UsesLocalWitnessesCompleteness k (level d s ind st i k).2) :
    Operations.forAllNoOffset
      { assert := fun e => Expression.eval env.toEnvironment e = 0,
        lookup := fun l => l.Completeness env.toEnvironment,
        interact := fun i => i.Guarantees env.toEnvironment,
        subcircuit := fun {m} s => s.ProverAssumptions env }
      (level d s ind st i k).2 := by
  simp only [circuit_norm, level, Circomlib.IsEqual.circuit, Circomlib.MultiMux1.circuit,
    Circomlib.Poseidon.Poseidon2.circuit, Circomlib.Poseidon.circuit,
    show params_t3.nPartial = 57 from rfl] at h hb ⊢
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_assoc, show 0 < 57 from by norm_num, ite_true] at h ⊢
  exact ⟨h.2.1, hb⟩

theorem completeness (MAX_DEPTH : ℕ) (hn : 2^MAX_DEPTH < BN254_PRIME) :
    GeneralFormalCircuit.Completeness F (Input := Inputs MAX_DEPTH) (Output := field)
      (main MAX_DEPTH hn) (fun input _ _ => ProverAssumptions MAX_DEPTH input)
      (fun _ _ _ => True) := by
  circuit_proof_start [Circomlib.Num2Bits.circuit, Circomlib.IsEqual.circuit]
  simp only [level_localLength, level_output'] at h_env ⊢
  obtain ⟨h_num, h_lv, -, h_out⟩ := h_env
  have h_bits := (h_num h_assumptions).2
  have hbit : ∀ i : Fin MAX_DEPTH,
      Expression.eval env.toEnvironment
          (Vector.mapRange MAX_DEPTH fun i => var (F := F) ⟨i₀ + i⟩)[i] =
        (Utils.Bits.fieldToBits MAX_DEPTH input_index)[i] := by
    intro i
    rw [← h_bits]
    simp [circuit_norm, Vector.getElem_mapRange]
  exact ⟨h_assumptions, fun i => level_completeness env MAX_DEPTH _ _ _ _ _ i
    (by rw [hbit i]; exact Utils.Bits.fieldToBits_bits i i.isLt) (h_lv i), h_out⟩

theorem poseidon_localLength' (x : Var (fields (3 - 1)) F) :
    (Circomlib.Poseidon.circuit params_t3).localLength x = 496 := poseidon_localLength x

theorem poseidon_output (x : Var (fields (3 - 1)) F) (o : ℕ) :
    (Circomlib.Poseidon.circuit params_t3).output x o = var ⟨o + 495⟩ := by
  simp only [circuit_norm, Circomlib.Poseidon.circuit, Circomlib.Poseidon.elaborated,
    show params_t3.nPartial = 57 from rfl]
  simp only [Nat.reduceMul, Nat.reduceAdd, show 0 < 57 from by norm_num, ite_true]

theorem level_computable (env env' : ProverEnvironment F) (P : Prop) (m k : ℕ) (d : Expression F)
    (s ind : Vector (Expression F) m) (st : Expression F × Expression F) (i : Fin m)
    (h : P → env.AgreesBelow k env' →
      st.1.eval env.toEnvironment = st.1.eval env'.toEnvironment ∧
      d.eval env.toEnvironment = d.eval env'.toEnvironment ∧
      s[i].eval env.toEnvironment = s[i].eval env'.toEnvironment ∧
      ind[i].eval env.toEnvironment = ind[i].eval env'.toEnvironment) :
    Operations.forAll k
      { witness := fun n _ compute => P → env.AgreesBelow n env' → compute.eval env = compute.eval env',
        subcircuit := fun n _ subcircuit => P → subcircuit.ComputableWitnesses n env env' }
      (level d s ind st i k).2 := by
  simp only [circuit_norm, level, Circomlib.IsEqual.circuit, Circomlib.MultiMux1.circuit,
    Circomlib.Poseidon.Poseidon2.circuit, poseidon_output]
  refine ⟨fun hP => ?_, fun hP hA => ?_, fun hP => ?_, fun hP => ?_, fun hP => ?_⟩
  · apply FormalCircuit.toSubcircuit_computableWitnesses _ rfl
    intro hA
    have h2 := (h hP hA).2.1
    simp only [circuit_norm] at h2 ⊢
    simp only [h2]
  · have h1 := (h hP (hA.of_le (by omega))).1
    simp (disch := omega) only [h1, hA.get_eq]
  · simp only [circuit_norm, Subcircuit.ComputableWitnesses, FormalAssertion.toSubcircuit,
      Operations.forAll_toFlat_iff, Operations.forAllFlat, Gadgets.Equality.circuit,
      Gadgets.Equality.main]
  · apply FormalCircuit.toSubcircuit_computableWitnesses _ rfl
    intro hA
    obtain ⟨h1, -, h3, h4⟩ := h hP (hA.of_le (by omega))
    simp only [circuit_norm] at h1 h3 h4 ⊢
    simp only [h1, h3, h4, and_self]
  · apply FormalCircuit.toSubcircuit_computableWitnesses _ rfl
    intro hA
    simp only [circuit_norm]
    rw [Vector.ext_iff]
    intro j hj
    simp only [Vector.getElem_mapRange]
    exact hA.get_eq (by omega)

theorem computableWitnesses (MAX_DEPTH : ℕ) (hn : 2^MAX_DEPTH < BN254_PRIME) :
    FormalCircuitBase.ComputableWitnesses (F := F) (Input := Inputs MAX_DEPTH) (Output := field)
      (main MAX_DEPTH hn) := by
  rintro n ⟨leaf, depth, index, siblings⟩ env env'
  simp only [circuit_norm, main, Circomlib.IsEqual.circuit, Circomlib.Num2Bits.circuit]
  simp only [level_localLength, level_output]
  have hif : (if h : 0 < MAX_DEPTH then MAX_DEPTH * 501 else 0) = MAX_DEPTH * 501 := by
    split <;> omega
  simp only [hif]
  refine ⟨⟨fun hI => ?_, fun i => ?_, fun hI => ?_, fun hI hA => ?_, fun hI => ?_⟩, fun hI hA => ?_⟩
  · apply GeneralFormalCircuit.toSubcircuit_computableWitnesses _ rfl
    intro _
    simp only [circuit_norm, hI.2.2.1]
  · apply level_computable
    intro hI hA
    refine ⟨?_, hI.2.1, ?_, ?_⟩
    · rw [foldlAcc_level, foldl_pair_fst]
      split_ifs with h0
      · exact hI.1
      · simp only [circuit_norm]
        exact hA.get_eq (by omega)
    · have := congrArg (·[i.val]) hI.2.2.2
      simp only [circuit_norm] at this ⊢
      exact this
    · simp only [circuit_norm, Vector.getElem_mapRange]
      exact hA.get_eq (by omega)
  · apply FormalCircuit.toSubcircuit_computableWitnesses _ (by
      simp only [circuit_norm, level_localLength, hif])
    intro _
    simp only [circuit_norm, hI.2.1]
  · have e1 : ∀ x : F × F,
        Expression.eval env.toEnvironment (Fin.foldl MAX_DEPTH (fun acc i =>
          ((var ⟨n + MAX_DEPTH + i * 501 + 500⟩ : Expression F),
            acc.2 + var ⟨n + MAX_DEPTH + i * 501 + 2⟩)) (leaf, (0 : Expression F))).1 =
        Expression.eval env'.toEnvironment (Fin.foldl MAX_DEPTH (fun acc i =>
          ((var ⟨n + MAX_DEPTH + i * 501 + 500⟩ : Expression F),
            acc.2 + var ⟨n + MAX_DEPTH + i * 501 + 2⟩)) (leaf, (0 : Expression F))).1 := by
      intro _
      rw [foldl_pair_fst]
      split_ifs with h0
      · exact hI.1
      · simp only [circuit_norm]
        exact hA.get_eq (by omega)
    have hs : ∑ i : Fin MAX_DEPTH,
          Expression.eval env.toEnvironment (var (F := F) ⟨n + MAX_DEPTH + i * 501 + 2⟩) =
        ∑ i : Fin MAX_DEPTH,
          Expression.eval env'.toEnvironment (var (F := F) ⟨n + MAX_DEPTH + i * 501 + 2⟩) :=
      Finset.sum_congr rfl (fun i _ => by
        simp only [circuit_norm]
        exact hA.get_eq (by omega))
    rw [foldl_pair_snd, foldl_pair_snd, hs, e1 (0, 0), hA.get_eq (by omega)]
    simp only [circuit_norm]
  · simp only [circuit_norm, Subcircuit.ComputableWitnesses, FormalAssertion.toSubcircuit,
      Operations.forAll_toFlat_iff, Operations.forAllFlat, Gadgets.Equality.circuit,
      Gadgets.Equality.main]
    simp only [level_localLength, hif]
    simp [circuit_norm]
  · simp only
    exact hA.get_eq (by omega)

theorem requirementsChannelsLawful (MAX_DEPTH : ℕ) (hn : 2^MAX_DEPTH < BN254_PRIME)
    (input : Var (Inputs MAX_DEPTH) F) (offset : ℕ) :
    ((main MAX_DEPTH hn input).operations offset).RequirementsChannelsLawful
      (elaborated MAX_DEPTH hn).channelsWithGuarantees [] := by
  have hP : (Circomlib.Poseidon.circuit params_t3).channelsWithRequirements = [] := rfl
  simp only [circuit_norm, main, Circomlib.IsEqual.circuit, Circomlib.Num2Bits.circuit]
  simp only [circuit_norm, level, Circomlib.MultiMux1.circuit, Circomlib.Poseidon.Poseidon2.circuit,
    Circomlib.IsEqual.circuit, hP]

def circuit (MAX_DEPTH : ℕ) (hn : 2^MAX_DEPTH < BN254_PRIME) :
    GeneralFormalCircuit F (Inputs MAX_DEPTH) field where
  main := main MAX_DEPTH hn
  elaborated := elaborated MAX_DEPTH hn
  Spec input out _ := Spec MAX_DEPTH input out
  ProverAssumptions input _ _ := ProverAssumptions MAX_DEPTH input
  soundness := soundness MAX_DEPTH hn
  completeness := completeness MAX_DEPTH hn
  requirementsChannelsLawful := requirementsChannelsLawful MAX_DEPTH hn
  computableWitnesses := computableWitnesses MAX_DEPTH hn

end PP.BinaryMerkleRoot
