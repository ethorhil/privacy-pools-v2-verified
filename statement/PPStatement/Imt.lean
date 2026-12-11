import PPStatement.Basic
import PPStatement.Tree

/-!
# The LeanIMT as the contracts store and update it

The storage algorithm of `@zk-kit/lean-imt.sol` 2.0.1 (`ref/InternalLeanIMT-2.0.1.sol`), as the
statement for the Privacy Pools v1 circuits modelled it, generic in the node hash
`h2`. Every v2 tree uses `PoseidonT3` for nodes (`ref/InternalLeanIMT-2.0.1.sol:67,140-160,262`);
the statement keeps it abstract. `TreeAgree` (proved in `TreeAgree.lean`) says the insertion
algorithm computes the level-by-level root `imtRoot` of `Tree.lean`.

Used by: the pool's state tree (`PoolVault.sol:126,178,225` through `_insertInStateTree`,
`:378-396`: `insert` for one leaf, `insertMany` for a transact's leaves); the keystore tree
(`Keystore.sol:212,264` insert, `:113,254` update).
-/

namespace PPStatement

variable (h2 : F → F → F)

/-- The storage of `LeanIMTData`. `leaves` replaces the mapping `leaf ↦ index + 1` by the list of
leaves in index order. -/
structure IMT where
  size : ℕ
  depth : ℕ
  sideNodes : ℕ → F
  leaves : List F

/-- An empty tree: all storage zero. -/
def IMT.empty : IMT := ⟨0, 0, fun _ => 0, []⟩

/-- The loop of `_insert`, `ref/InternalLeanIMT-2.0.1.sol:63-75`: for `level < depth`, if bit
`level` of `index` is 1 hash `sideNodes[level]` on the left, else store the node in
`sideNodes[level]`. Returns the final node and the side nodes. -/
def insertClimb (index depth : ℕ) (leaf : F) (side : ℕ → F) : F × (ℕ → F) :=
  (List.range depth).foldl
    (fun acc level =>
      if (index >>> level) % 2 = 1 then (h2 (acc.2 level) acc.1, acc.2)
      else (acc.1, Function.update acc.2 level acc.1))
    (leaf, side)

/-- `_insert` without its three revert checks, `ref/InternalLeanIMT-2.0.1.sol:49-82`. -/
def IMT.push (t : IMT) (leaf : F) : IMT :=
  let index := t.size
  let d := if 2 ^ t.depth < index + 1 then t.depth + 1 else t.depth
  let r := insertClimb h2 index d leaf t.sideNodes
  { size := index + 1, depth := d, sideNodes := Function.update r.2 d r.1,
    leaves := t.leaves ++ [leaf] }

/-- `_insert` with its checks, `ref/InternalLeanIMT-2.0.1.sol:41-47`: reverts (`none`) on a zero
leaf or a leaf already present. The check `leaf >= SNARK_SCALAR_FIELD` is vacuous on `F`; that the
uint256 leaves the contracts insert are Poseidon outputs, hence below `r`, is assumption K13 in
`ASSUMPTIONS.md`. -/
def IMT.insert (t : IMT) (leaf : F) : Option IMT :=
  if leaf = 0 ∨ leaf ∈ t.leaves then none else some (IMT.push h2 t leaf)

/-- `_insertMany`, `ref/InternalLeanIMT-2.0.1.sol:91-...`: reverts if any leaf is zero, already
present, or repeated in the batch (`:96-107`: each leaf is entered in the index map before the
next is checked). Modelled as inserting the leaves one by one: that the batched level-by-level
recomputation gives the same storage as `_insert` repeated is part of assumption K16
in `ASSUMPTIONS.md` (zk-kit's documented intent; not checked here). -/
def IMT.insertMany (t : IMT) (ls : List F) : Option IMT :=
  ls.foldlM (IMT.insert h2) t

/-- `_root`: `sideNodes[depth]`, `ref/InternalLeanIMT-2.0.1.sol:346-348`. -/
def IMT.root (t : IMT) : F := t.sideNodes t.depth

/-- `_has`: `leaves[leaf] != 0`, `ref/InternalLeanIMT-2.0.1.sol:325-327`. -/
def IMT.has (t : IMT) (leaf : F) : Prop := leaf ∈ t.leaves

/-- Insert a list of leaves in order, without checks. -/
def IMT.pushAll (L : List F) : IMT := L.foldl (IMT.push h2) IMT.empty

/-- The LeanIMT root of a leaf list in index order, as the contract computes it. The empty list
has root 0. -/
def leanRoot (L : List F) : F := (IMT.pushAll h2 L).root

/-- The depth the contract records for a leaf list. -/
def leanDepth (L : List F) : ℕ := (IMT.pushAll h2 L).depth

/-- The insertion algorithm and the level-by-level tree of `Tree.lean` agree: same root and same
depth, for every non-empty leaf list. Proved: `treeAgree` in `TreeAgree.lean`. -/
def TreeAgree : Prop :=
  ∀ L : List F, L ≠ [] →
    imtRoot h2 L = some (leanRoot h2 L) ∧ leanDepth h2 L = imtDepth L.length

/-- `_update` of an existing leaf, as the keystore uses it (`Keystore.sol:111-113,248-256`), at
the level of meaning: the leaf at the old leaf's index is replaced, every other leaf keeps its
index, and the root becomes the level-by-level root of the new list. Reverts if the old leaf is
absent or the new leaf already present (`ref/InternalLeanIMT-2.0.1.sol:235-241`), or if the
sibling nodes are wrong (`:291-293`; not modelled: a wrong path only reverts). That the storage
algorithm `:229-302` computes this root is part of assumption K16 in `ASSUMPTIONS.md`. The new
leaf is never 0 here: it is a Poseidon output (`Keystore.sol:112`). -/
def updateLeaves (L : List F) (old new : F) : Option (List F) :=
  if old ∉ L ∨ new ∈ L then none
  else some (L.map (fun x => if x = old then new else x))

end PPStatement
