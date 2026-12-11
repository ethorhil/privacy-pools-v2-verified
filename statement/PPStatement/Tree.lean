import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log

/-!
# The LeanIMT and membership in it

The same tree as in the statement for the Privacy Pools v1 circuits; the definitions are restated
here so that this package builds on its own.

All three trees of v2 are zk-kit LeanIMTs with the two-input Poseidon as node hash: the state
tree (`PoolVault.sol:21,378-396`), the keystore tree (`Keystore.sol:9,248-266`), and the
association-set tree, which the SDK and the ASP build with the same library
(`core-sdk/src/services/MerkleService.ts:1,138,146-148`; `mock-asp/src/core/AspState.ts:126-127`).
Generic in the node type `F` and the node hash `h`.
-/

namespace PPStatement

universe u
variable {F : Type u}

/-- One level up: pair nodes left to right, hash each pair, lift a last node without sibling. -/
def levelUp (h : F → F → F) : List F → List F
  | a :: b :: rest => h a b :: levelUp h rest
  | l => l

theorem levelUp_length_le (h : F → F → F) : ∀ l : List F, (levelUp h l).length ≤ l.length
  | a :: b :: rest => by
      simp only [levelUp, List.length_cons]
      have := levelUp_length_le h rest
      omega
  | [] => by simp [levelUp]
  | [_] => by simp [levelUp]

/-- The root of a LeanIMT with leaves `l` in insertion order. The empty tree has no root: the
contracts never accept the root 0 (`RootBufferUpgradeable.sol:65`; `Keystore.sol:183`;
`ASPRegistry.sol` `updateASPRoot` refuses 0). -/
def imtRoot (h : F → F → F) : List F → Option F
  | [] => none
  | [a] => some a
  | a :: b :: rest => imtRoot h (h a b :: levelUp h rest)
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have := levelUp_length_le h rest
  omega

/-- The pairs hashed on one level. -/
def levelPairs : List F → List (F × F)
  | a :: b :: rest => (a, b) :: levelPairs rest
  | _ => []

/-- Every pair hashed while computing the root of `l`. -/
def imtPairs (h : F → F → F) : List F → List (F × F)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: levelPairs rest ++ imtPairs h (h a b :: levelUp h rest)
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have := levelUp_length_le h rest
  omega

/-- LeanIMT depth for `n` leaves: the least `d` with `n ≤ 2^d`. -/
def imtDepth (n : ℕ) : ℕ := Nat.clog 2 n

/-- One hashing step of a Merkle path: the sibling, and whether the current node is the left
child. The encoding of paths in the circuit's inputs (sibling arrays padded with zeros, an index,
a depth, `core-sdk/src/services/WitnessPreparationService.ts:206-227`) is not part of the
statement. -/
structure Step (F : Type u) where
  sibling : F
  isLeft : Bool

/-- The pair a step hashes. -/
def Step.pair (st : Step F) (x : F) : F × F :=
  if st.isLeft then (x, st.sibling) else (st.sibling, x)

/-- Apply a list of steps, bottom up. -/
def climb (h : F → F → F) (x : F) : List (Step F) → F
  | [] => x
  | st :: rest => climb h (h (st.pair x).1 (st.pair x).2) rest

/-- Every pair hashed along a path. -/
def pathPairs (h : F → F → F) (x : F) : List (Step F) → List (F × F)
  | [] => []
  | st :: rest => st.pair x :: pathPairs h (h (st.pair x).1 (st.pair x).2) rest

/-- What reaching the root of a tree with leaves `L` means: `x` is a leaf, unless one of three
named hash events happened:
(a) `x` equals an inner node of the tree;
(b) a pair on the path hashes to a leaf;
(c) a pair on the path and a different pair of the tree hash to the same value.
In v2 every leaf of every tree is a Poseidon output of another arity than the node hash (state
and keystore leaves: three inputs; association-set leaves: one input), so (a) and (b) are
cross-arity collisions and (c) is a two-input collision. -/
def MemberOrBreak (h : F → F → F) (L : List F) (x : F) (path : List (Step F)) : Prop :=
  x ∈ L ∨
  (∃ q ∈ imtPairs h L, h q.1 q.2 = x) ∨
  (∃ p ∈ pathPairs h x path, h p.1 p.2 ∈ L) ∨
  (∃ p ∈ pathPairs h x path, ∃ q ∈ imtPairs h L, p ≠ q ∧ h p.1 p.2 = h q.1 q.2)

/-- M1, statement-side fact: a path from `x` to the root of `L` makes `x` a leaf of `L`, or one of
the named events happened. Proved below (`membershipSound`). -/
def MembershipSound (h : F → F → F) : Prop :=
  ∀ (L : List F) (x R : F) (path : List (Step F)),
    imtRoot h L = some R → climb h x path = R → MemberOrBreak h L x path

/-- M2, the converse an honest prover relies on: every leaf of a non-empty LeanIMT has a path to
the root with at most `imtDepth` steps. Proved below (`membershipComplete`). -/
def MembershipComplete (h : F → F → F) : Prop :=
  ∀ (L : List F) (x R : F), imtRoot h L = some R → x ∈ L →
    ∃ path : List (Step F), climb h x path = R ∧ path.length ≤ imtDepth L.length

/-- No node of the tree with leaves `L` is zero: no leaf and no computed hash. The SDK pads
sibling lists with zeros (`core-sdk/src/services/MerkleService.ts:80-85`), so a real zero sibling
cannot be told from padding; the honest direction assumes none. -/
def NoZeroNode [Zero F] (h : F → F → F) (L : List F) : Prop :=
  (0 : F) ∉ L ∧ ∀ q ∈ imtPairs h L, h q.1 q.2 ≠ 0

/-! ## M1 and M2, proved

Ported unchanged from the statement for the v1 circuits. `membershipSound` proves M1 and `membershipComplete` proves M2, for every node hash. -/

/-! ## Equation lemmas -/

theorem levelUp_cons_cons (h : F → F → F) (a b : F) (rest : List F) :
    levelUp h (a :: b :: rest) = h a b :: levelUp h rest := rfl

theorem imtRoot_cons_cons (h : F → F → F) (a b : F) (rest : List F) :
    imtRoot h (a :: b :: rest) = imtRoot h (levelUp h (a :: b :: rest)) := by
  rw [imtRoot, levelUp_cons_cons]

theorem imtPairs_cons_cons (h : F → F → F) (a b : F) (rest : List F) :
    imtPairs h (a :: b :: rest) =
      levelPairs (a :: b :: rest) ++ imtPairs h (levelUp h (a :: b :: rest)) := by
  rw [imtPairs, levelUp_cons_cons, levelPairs]

/-! ## One level -/

theorem mem_levelUp (h : F → F → F) :
    ∀ (l : List F) (x : F), x ∈ levelUp h l → x ∈ l ∨ ∃ q ∈ levelPairs l, h q.1 q.2 = x
  | a :: b :: rest, x, hx => by
      rw [levelUp_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inr ⟨(a, b), by simp [levelPairs], rfl⟩
      · rcases mem_levelUp h rest x hx with hx | ⟨q, hq, hqx⟩
        · exact Or.inl (by simp [hx])
        · exact Or.inr ⟨q, by simp [levelPairs, hq], hqx⟩
  | [], x, hx => Or.inl hx
  | [_], x, hx => Or.inl hx

theorem mem_levelPairs :
    ∀ (l : List F) (q : F × F), q ∈ levelPairs l → q.1 ∈ l ∧ q.2 ∈ l
  | a :: b :: rest, q, hq => by
      simp only [levelPairs, List.mem_cons] at hq
      rcases hq with rfl | hq
      · simp
      · have := mem_levelPairs rest q hq
        simp [this]
  | [], q, hq => by simp [levelPairs] at hq
  | [_], q, hq => by simp [levelPairs] at hq

theorem length_levelUp (h : F → F → F) :
    ∀ l : List F, (levelUp h l).length = (l.length + 1) / 2
  | a :: b :: rest => by
      rw [levelUp_cons_cons]
      simp only [List.length_cons, length_levelUp h rest]
      omega
  | [] => by simp [levelUp]
  | [_] => by simp [levelUp]

/-! ## M1 -/

/-- A node of the tree: a leaf, or the hash of a pair hashed while building the root. -/
def IsNode (h : F → F → F) (L : List F) (x : F) : Prop :=
  x ∈ L ∨ ∃ q ∈ imtPairs h L, h q.1 q.2 = x

theorem isNode_of_levelUp (h : F → F → F) (a b : F) (rest : List F) (x : F)
    (hx : IsNode h (levelUp h (a :: b :: rest)) x) : IsNode h (a :: b :: rest) x := by
  rcases hx with hx | ⟨q, hq, hqx⟩
  · rcases mem_levelUp h _ x hx with hx | ⟨q, hq, hqx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨q, by rw [imtPairs_cons_cons]; exact List.mem_append_left _ hq, hqx⟩
  · exact Or.inr ⟨q, by rw [imtPairs_cons_cons]; exact List.mem_append_right _ hq, hqx⟩

theorem root_isNode (h : F → F → F) :
    ∀ (L : List F) (R : F), imtRoot h L = some R → IsNode h L R
  | [], R, hR => by simp [imtRoot] at hR
  | [a], R, hR => by
      simp only [imtRoot, Option.some.injEq] at hR
      exact Or.inl (by simp [hR])
  | a :: b :: rest, R, hR => by
      rw [imtRoot_cons_cons] at hR
      exact isNode_of_levelUp h a b rest R (root_isNode h _ R hR)
termination_by L => L.length
decreasing_by
  rw [levelUp_cons_cons]
  simp only [List.length_cons]
  have := levelUp_length_le h rest
  omega

theorem imtPairs_components (h : F → F → F) :
    ∀ (L : List F) (q : F × F), q ∈ imtPairs h L → IsNode h L q.1 ∧ IsNode h L q.2
  | [], q, hq => by simp [imtPairs] at hq
  | [_], q, hq => by simp [imtPairs] at hq
  | a :: b :: rest, q, hq => by
      rw [imtPairs_cons_cons, List.mem_append] at hq
      rcases hq with hq | hq
      · have := mem_levelPairs _ q hq
        exact ⟨Or.inl this.1, Or.inl this.2⟩
      · have := imtPairs_components h _ q hq
        exact ⟨isNode_of_levelUp h a b rest _ this.1, isNode_of_levelUp h a b rest _ this.2⟩
termination_by L => L.length
decreasing_by
  rw [levelUp_cons_cons]
  simp only [List.length_cons]
  have := levelUp_length_le h rest
  omega

/-- The path induction: if the end of a climb is a node, the start is a node or the path shows a
break of kind (b) or (c). -/
theorem climb_node (h : F → F → F) (L : List F) :
    ∀ (path : List (Step F)) (x : F), IsNode h L (climb h x path) →
      IsNode h L x ∨
      (∃ p ∈ pathPairs h x path, h p.1 p.2 ∈ L) ∨
      (∃ p ∈ pathPairs h x path, ∃ q ∈ imtPairs h L, p ≠ q ∧ h p.1 p.2 = h q.1 q.2)
  | [], x, hx => Or.inl hx
  | st :: rest, x, hx => by
      simp only [climb] at hx
      simp only [pathPairs, List.mem_cons]
      rcases climb_node h L rest _ hx with hy | ⟨p, hp, hpL⟩ | ⟨p, hp, q, hq, hne, heq⟩
      · rcases hy with hy | ⟨q, hq, hqy⟩
        · exact Or.inr (Or.inl ⟨st.pair x, Or.inl rfl, hy⟩)
        · by_cases hpq : st.pair x = q
          · subst hpq
            have hc := imtPairs_components h L _ hq
            left
            unfold Step.pair at hc
            split at hc
            · exact hc.1
            · exact hc.2
          · exact Or.inr (Or.inr ⟨st.pair x, Or.inl rfl, q, hq, hpq, hqy.symm⟩)
      · exact Or.inr (Or.inl ⟨p, Or.inr hp, hpL⟩)
      · exact Or.inr (Or.inr ⟨p, Or.inr hp, q, hq, hne, heq⟩)

theorem membershipSound (h : F → F → F) : MembershipSound h := by
  intro L x R path hR hclimb
  have hRn := root_isNode h L R hR
  rw [← hclimb] at hRn
  rcases climb_node h L path x hRn with (hx | hx) | hb | hc
  · exact Or.inl hx
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr (Or.inl hb))
  · exact Or.inr (Or.inr (Or.inr hc))

/-! ## M2 -/

theorem climb_append (h : F → F → F) :
    ∀ (p q : List (Step F)) (x : F), climb h x (p ++ q) = climb h (climb h x p) q
  | [], _, _ => rfl
  | st :: rest, q, x => by
      simp only [List.cons_append, climb]
      exact climb_append h rest q _

theorem levelUp_step (h : F → F → F) :
    ∀ (l : List F) (x : F), x ∈ l →
      ∃ path : List (Step F), climb h x path ∈ levelUp h l ∧ path.length ≤ 1
  | a :: b :: rest, x, hx => by
      rw [levelUp_cons_cons]
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact ⟨[⟨b, true⟩], by simp [climb, Step.pair], by simp⟩
      · exact ⟨[⟨a, false⟩], by simp [climb, Step.pair], by simp⟩
      · obtain ⟨path, hp, hlen⟩ := levelUp_step h rest x hx
        exact ⟨path, List.mem_cons_of_mem _ hp, hlen⟩
  | [], x, hx => ⟨[], hx, by simp⟩
  | [_], x, hx => ⟨[], hx, by simp⟩

theorem membershipComplete_aux (h : F → F → F) :
    ∀ (L : List F) (x R : F), imtRoot h L = some R → x ∈ L →
      ∃ path : List (Step F), climb h x path = R ∧ path.length ≤ imtDepth L.length
  | [], _, _, hR, _ => by simp [imtRoot] at hR
  | [a], x, R, hR, hx => by
      simp only [imtRoot, Option.some.injEq] at hR
      simp only [List.mem_singleton] at hx
      exact ⟨[], by simp [climb, hx, hR], by simp⟩
  | a :: b :: rest, x, R, hR, hx => by
      rw [imtRoot_cons_cons] at hR
      obtain ⟨p1, hp1, hlen1⟩ := levelUp_step h _ x hx
      obtain ⟨p2, hp2, hlen2⟩ := membershipComplete_aux h _ _ R hR hp1
      refine ⟨p1 ++ p2, by rw [climb_append, hp2], ?_⟩
      rw [length_levelUp] at hlen2
      have hd : imtDepth (a :: b :: rest).length =
          imtDepth (((a :: b :: rest).length + 1) / 2) + 1 := by
        unfold imtDepth
        rw [Nat.clog_of_two_le (by omega) (by simp)]
        rfl
      rw [hd, List.length_append]
      omega
termination_by L => L.length
decreasing_by
  rw [levelUp_cons_cons]
  simp only [List.length_cons]
  have := levelUp_length_le h rest
  omega

theorem membershipComplete (h : F → F → F) : MembershipComplete h :=
  membershipComplete_aux h

end PPStatement
