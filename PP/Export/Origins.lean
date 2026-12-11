import Clean.Backends.Circom.Compile
import Clean.Backends.Circom.R1CS
import PP.Export.TransactOps
import PP.Export.DepositOps
import PP.Export.RagequitOps

/-! Executable: the origin of every wire of the copy's `.r1cs`, for the comparison with the
deployed circuit to join with the deployed `.sym` (`tools/match-join-names.py`). Tooling only; the
copy is not touched.
Usage: `lake env lean --run PP/Export/Origins.lean <N> <M> [file]`, N, M in 1..5, or
`... deposit [file]`, `... ragequit [file]`. Writes `file`
(all columns) and, next to it, `.names.tsv` (`wire<TAB>path`): one line per wire that is not the
constant, an input or an output; `path` = `<deployed instance>[~<sub>]#<pos>`, or
`main.contextSquared` for the one main-level witness (Transact, Deposit), or `main.assertEq[<top>]~...` inside a `===`.

CLean names every gadget `"anonymous"`, so a wire's origin is structural: the ordinal of its
top-level gadget instance (`top`), the child ordinals below it (`sub`), and its position in the
innermost gadget (`pos`: `w<k>` its k-th local witness, `a<k>.<t>` the t-th product intermediate
of its k-th assert). `top` is labelled with the deployed component name and type from the
template's order (`topTable`), which the copy keeps; a type whose instances differ in witness
count, or a known count that differs, fails the run.

Self-checks (each failure exits 1): the walk's operation and witness counts equal
`Operations.toFlat`'s; the constraints from `processOps` run one operation at a time equal those
of the one-shot run `compileR1CS` uses (so the intermediates are numbered as CLean numbers them);
the rows are a bijection onto `0..nWires-1`. -/

open Backends.Circom
open Specs.Poseidon (F BN254_PRIME)

namespace PP.Export.Origins

/-- A flat operation with the path of its innermost gadget: top-level ordinal first. -/
structure Item where
  path : List ℕ
  op : FlatOperation F

partial def flatNested (path : List ℕ) (children : List (NestedOperations F)) : Array Item :=
  Id.run do
    let mut out : Array Item := #[]
    let mut k := 0
    for c in children do
      match c with
      | .single op => out := out.push ⟨path, op⟩
      | .nested (_, lst) =>
        out := out ++ flatNested (path ++ [k]) lst
        k := k + 1
    return out

/-- The walk, and the number of top-level gadget instances. -/
def flatTop (ops : List (Operation F)) : Array Item × ℕ := Id.run do
  let mut out : Array Item := #[]
  let mut k := 0
  for op in ops do
    match op with
    | .witness m c => out := out.push ⟨[], .witness m c⟩
    | .assert e => out := out.push ⟨[], .assert e⟩
    | .lookup l => out := out.push ⟨[], .lookup l⟩
    | .interact i => out := out.push ⟨[], .interact i⟩
    | .subcircuit s =>
      match s.ops with
      | .nested (_, lst) => out := out ++ flatNested [k] lst
      | .single o => out := out.push ⟨[k], o⟩
      k := k + 1
  return (out, k)

/-- Deployed component name and type of each top-level instance of `Transact(N, M, 22, 18, 18)`,
in the template's order (`Transact.circom` components, `docs/mirror-map.md`). -/
def topTable (N M : ℕ) : Array (String × String) :=
  #[("main.tokenIdRangeCheck", "Num2Bits(160)"), ("main.tokenIdOutRangeCheck", "Num2Bits(160)"),
    ("main.authDigestHasher", "Poseidon(2)"), ("main.keyLeaf", "KeystoreLeaf"),
    ("main.authorizationProof", "BinaryMerkleRoot(18)"),
    ("main.keystoreDepthRange", "Num2Bits(6)"), ("main.keystoreDepthCheck", "LessEqThan(6)")] ++
  ((List.range N).flatMap fun i =>
    [(s!"main.stateDepthRange[{i}]", "Num2Bits(6)"),
     (s!"main.stateDepthCheck[{i}]", "LessEqThan(6)"),
     (s!"main.associationSetDepthRange[{i}]", "Num2Bits(6)"),
     (s!"main.associationSetDepthCheck[{i}]", "LessEqThan(6)"),
     (s!"main.valueRangeChecks[{i}]", "Num2Bits(128)"),
     (s!"main.noteAddrHashers[{i}]", "Poseidon(2)"),
     (s!"main.inputNoteCommitments[{i}]", "NoteCommitment"),
     (s!"main.timestampedLeafHashers[{i}]", "Poseidon(3)"),
     (s!"main.inputMerkleProofs[{i}]", "BinaryMerkleRoot(22)"),
     (s!"main.labelHashers[{i}]", "Poseidon(1)"),
     (s!"main.associationSetProofs[{i}]", "BinaryMerkleRoot(18)"),
     (s!"main.nullifierHashers[{i}]", "Poseidon(2)")]).toArray ++
  ((List.range M).flatMap fun j =>
    [(s!"main.outputValueRangeChecks[{j}]", "Num2Bits(128)"),
     (s!"main.outputNoteCommitments[{j}]", "NoteCommitment")]).toArray ++
  #[("main.conservation", s!"ValueConservation({N},{M})"), ("main.amountOutIsZero", "IsZero")]

/-- Witness counts known from the copy's lemmas (`PP/Circuit/Transact.lean:133-143`). -/
def knownLength : String → Option ℕ
  | "Num2Bits(6)" => some 6
  | "Num2Bits(128)" => some 128
  | "Num2Bits(160)" => some 160
  | "Poseidon(1)" => some 401
  | "Poseidon(2)" => some 496
  | "Poseidon(3)" => some 577
  | "NoteCommitment" => some 1197
  | _ => none

def joinPath (l : List ℕ) : String :=
  if l.isEmpty then "-" else ".".intercalate (l.map toString)

/-! ### Inner names of `ValueConservation(N, M)`

The copy's `PP.ValueConservation.main` as a tree (children are the nested subcircuits, in order;
every `<==` and `===` is a child without witnesses): `N + M + 1` `Num2Bits(128)` (input values,
output values, amountOut); `N + M` assert children (`inputSum[1..]`, `outputSum[1..]`, `totalOut`,
`totalIn === totalOut`); per output `o` a block of `2N + 2M + 4`: `inputAccum[o][0]`, then per
input `i` `IsEqual` and the assert of `inputAccum[o][i+1]`, `outputAccum[o][0]`, per output `j`
`IsEqual` and the assert of `outputAccum[o][j+1]`, `LessEqThan(128)`, `=== 1`; then per output
`IsZero` and `=== 0`. The witnesses of the `<==` lines sit in the gadget's own node, in program
order. Inside the gadgets (CLean `Circomlib`): `Num2Bits` node `[0]` holds `out[0..n-1]`;
`IsEqual` child `[0]` is its `IsZero` (`w0` `inv`, `w1` `out`); `LessEqThan(128)` child `[0]` is
`LessThan` (`w0` its `out`), whose `[0, 0]` holds `Num2Bits(129)`'s `out[0..128]`. -/

def wIdx (pos : String) : Option ℕ :=
  if pos.startsWith "w" then (pos.drop 1).toNat? else none

/-- The deployed name, relative to `main.conservation`, of a witness of the copy's
`ValueConservation(N, M)` at child path `sub` and position `pos`; `none` for anything else. -/
def vcRel (N M : ℕ) (sub : List ℕ) (pos : String) : Option String := do
  let k ← wIdx pos
  match sub with
  | [] =>
    if k < N - 1 then return s!"inputSum[{k + 1}]"
    if k < N - 1 + (M - 1) then return s!"outputSum[{k - (N - 1) + 1}]"
    if k = N + M - 2 then return "totalOut"
    let r := k - (N + M - 1)
    let o := r / (2 + N + M)
    let q := r % (2 + N + M)
    if o ≥ M then none
    if q ≤ N then return s!"inputAccum[{o}][{q}]"
    return s!"outputAccum[{o}][{q - N - 1}]"
  | c :: rest =>
    let base := 2 * N + 2 * M + 1
    let B := 2 * N + 2 * M + 4
    if c < N + M + 1 then
      if rest ≠ [0] ∨ k ≥ 128 then none
      let nm := if c < N then s!"inputValueRangeChecks[{c}]"
        else if c < N + M then s!"outputValueRangeChecks[{c - N}]" else "amountOutRangeCheck"
      return s!"{nm}.out[{k}]"
    if c < base then none
    if c < base + M * B then
      let o := (c - base) / B
      let q := (c - base) % B
      let isEq (nm : String) : Option String :=
        if rest = [0] ∧ k = 0 then some s!"{nm}.isz.inv"
        else if rest = [0] ∧ k = 1 then some s!"{nm}.isz.out" else none
      if q % 2 = 1 ∧ q < 2 * N then return ← isEq s!"labelMatches[{o}][{q / 2}]"
      if q % 2 = 0 ∧ 2 + 2 * N ≤ q ∧ q < 2 + 2 * N + 2 * M then
        return ← isEq s!"outputLabelMatches[{o}][{(q - 2 - 2 * N) / 2}]"
      if q = 2 + 2 * N + 2 * M then
        if rest = [0] ∧ k = 0 then return s!"conservationChecks[{o}].lt.out"
        if rest = [0, 0, 0] ∧ k ≤ 128 then return s!"conservationChecks[{o}].lt.n2b.out[{k}]"
      none
    let r := c - base - M * B
    if r % 2 = 0 ∧ r / 2 < M ∧ rest = [] then
      if k = 0 then return s!"labelInherited[{r / 2}].inv"
      if k = 1 then return s!"labelInherited[{r / 2}].out"
    none

structure Row where
  kind : String
  leanVar : String
  path : List ℕ
  pos : String
deriving Inhabited

/-- Equality of two constraint lists. -/
def sameConstraints (a b : List (Constraint F)) : Bool :=
  a.length == b.length && (a.zip b).all fun (x, y) =>
    decide (x.1 = y.1) && decide (x.2.1 = y.2.1) && decide (x.2.2 = y.2.2)

/-- The export of one circuit: its name, ops, output variables, input count, top-level table, and
the names of its main-level witnesses (used only when their count matches). -/
def run (circ : String) (ops : List (Operation F)) (outs : List ℕ) (nIn : ℕ)
    (table : Array (String × String)) (mainNames : List String)
    (relOf : String → List ℕ → String → Option String) (file : String) : IO UInt32 := do
  let fail (msg : String) : IO UInt32 := do IO.eprintln s!"FAIL: {msg}"; return 1
  let (items, nTop) := flatTop ops
  let flat := Operations.toFlat ops
  -- check 1: the walk covers the flat operations
  if items.size ≠ flat.length then return ← fail s!"walk has {items.size} ops, toFlat {flat.length}"
  -- witnesses
  let mut wpos : Std.HashMap (List ℕ) ℕ := {}
  let mut apos : Std.HashMap (List ℕ) ℕ := {}
  let mut topLen : Array ℕ := Array.replicate nTop 0
  let mut varRows : Array Row := #[]
  let mut v := nIn
  for it in items do
    match it.op with
    | .witness m _ =>
      let p := wpos.getD it.path 0
      for t in List.range m do
        varRows := varRows.push ⟨"witness", toString (v + t), it.path, s!"w{p + t}"⟩
      wpos := wpos.insert it.path (p + m)
      if let some k := it.path.head? then topLen := topLen.modify k (· + m)
      v := v + m
    | .assert _ => pure ()
    | _ => return ← fail "lookup or interaction in the ops"
  let nW := v - nIn
  if nW ≠ FlatOperation.localLength flat then
    return ← fail s!"walk has {nW} witnesses, toFlat {FlatOperation.localLength flat}"
  -- check 2: the instances with witnesses, in order, are the table's gadgets (the others are the
  -- copy's `===` lines, each a subcircuit without witnesses); type labels against witness counts
  let gadgets := (List.range nTop).filter (topLen[·]! > 0)
  if gadgets.length ≠ table.size then
    IO.eprintln s!"top-level witness counts: {topLen}"
    return ← fail s!"{gadgets.length} gadget instances, table has {table.size}"
  let mut label : Array (String × String) := Array.replicate nTop ("main", "assertEq")
  for (k, e) in gadgets.zip table.toList do
    label := label.set! k e
  let mut typeLen : Std.HashMap String ℕ := {}
  for k in gadgets do
    let (name, ty) := label[k]!
    let len := topLen[k]!
    if let some e := knownLength ty then
      if e ≠ len then return ← fail s!"{name} ({ty}) has {len} witnesses, expected {e}"
    match typeLen.get? ty with
    | some e => if e ≠ len then return ← fail s!"{name} ({ty}) has {len} witnesses, other {ty} {e}"
    | none => typeLen := typeLen.insert ty len
  -- intermediates: processOps one assert at a time, from the first free signal
  let vm : VarMap := { (VarMap.init nIn 4 BN254_PRIME) with
    numOutputs := outs.length, outputVars := outs }
  let total := 1 + nIn + nW
  let mut st : FlattenState F := { nextSignal := total }
  let mut auxRows : Array Row := #[]
  for it in items do
    if let .assert _ := it.op then
      let a := apos.getD it.path 0
      apos := apos.insert it.path (a + 1)
      let (cs, ns) ← IO.ofExcept (processOps vm [it.op] st)
      for t in List.range (ns - st.nextSignal) do
        auxRows := auxRows.push ⟨"aux", "-", it.path, s!"a{a}.{t}"⟩
      st := { nextSignal := ns, constraints := cs }
  -- check 3: equal to the one-shot run
  let (csAll, nAll) ← IO.ofExcept (processOps vm flat { nextSignal := total })
  if nAll ≠ st.nextSignal then return ← fail s!"one-shot nWires {nAll}, stepwise {st.nextSignal}"
  if !sameConstraints csAll st.constraints then return ← fail "one-shot and stepwise constraints differ"
  -- rows by signal
  let mut bySig : Array (Option Row) := Array.replicate nAll none
  let place (bySig : Array (Option Row)) (s : ℕ) (r : Row) : Except String (Array (Option Row)) :=
    if h : s < bySig.size then
      if bySig[s].isSome then .error s!"signal {s} twice" else .ok (bySig.set s (some r))
    else .error s!"signal {s} out of range"
  bySig ← IO.ofExcept (place bySig 0 ⟨"const", "-", [], "-"⟩)
  for i in List.range nIn do
    bySig ← IO.ofExcept (place bySig (signalOfVar vm i) ⟨"input", toString i, [], s!"in{i}"⟩)
  for r in varRows do
    let x := r.leanVar.toNat!
    let r := if outs.contains x then { r with kind := "output" } else r
    bySig ← IO.ofExcept (place bySig (signalOfVar vm x) r)
  for t in List.range auxRows.size do
    bySig ← IO.ofExcept (place bySig (total + t) auxRows[t]!)
  -- check 4: bijection
  let mut names : Array String := #[]
  let mut lines : Array String := #["signal\tkind\tleanVar\ttop\tcircomPrefix\ttype\tsub\tpos\trel"]
  let mut relSeen : Std.HashSet String := {}
  let mut relCount := 0
  for s in List.range nAll do
    match bySig[s]! with
    | none => return ← fail s!"signal {s} has no origin"
    | some r =>
      let (top, pre, ty, sub) := match r.path with
        | [] => ("-", "main", "main", "-")
        | k :: rest => (toString k, label[k]!.1, label[k]!.2, joinPath rest)
      -- check 5: every witness of a type with inner names has one, and no name twice
      let rel : Option String := match r.path with
        | k :: rest => if r.kind = "witness" then relOf label[k]!.2 rest r.pos else none
        | [] => none
      if let some k := r.path.head? then
        if r.kind = "witness" ∧ (relOf label[k]!.2 [] "w0").isSome ∧ rel.isNone then
          return ← fail s!"signal {s}: {label[k]!.1} {sub} {r.pos} has no inner name"
      if let some n := rel then
        if relSeen.contains s!"{pre}.{n}" then return ← fail s!"inner name {pre}.{n} twice"
        relSeen := relSeen.insert s!"{pre}.{n}"
        relCount := relCount + 1
      lines := lines.push s!"{s}\t{r.kind}\t{r.leanVar}\t{top}\t{pre}\t{ty}\t{sub}\t{r.pos}\t{rel.getD "-"}"
      if r.kind = "witness" ∨ r.kind = "aux" then
        let path := match r.path with
          | [] =>
            let k := (r.pos.drop 1).toNat!
            if mainNames.length = wpos.getD [] 0 then s!"main.{mainNames[k]!}" else s!"main#{r.pos}"
          | k :: rest =>
            let inst := if label[k]!.2 = "assertEq" then s!"main.assertEq[{k}]" else label[k]!.1
            let sub := if rest.isEmpty then "" else "~" ++ joinPath rest
            match rel with
            | some n => s!"{inst}.{n}"
            | none => s!"{inst}{sub}#{r.pos}"
        names := names.push s!"{s}\t{path}"
  IO.FS.writeFile file ("\n".intercalate lines.toList ++ "\n")
  let base := s!"{circ}.names.tsv"
  let namesFile := match (System.FilePath.mk file).parent with
    | some d => (d / base).toString
    | none => base
  IO.FS.writeFile namesFile ("\n".intercalate names.toList ++ "\n")
  IO.println s!"wrote {namesFile}: {names.size} lines"
  IO.println s!"{circ}: nWires {nAll} = 1 + {nIn} inputs + {nW} witnesses + {auxRows.size} aux; outputs {outs.length}; {nTop} top-level instances; constraints {csAll.length}"
  IO.println s!"main-level witnesses {wpos.getD [] 0}, main-level asserts {apos.getD [] 0}, assertEq instances {nTop - gadgets.length}"
  for (ty, len) in typeLen.toList.mergeSort (fun a b => a.1 ≤ b.1) do
    IO.println s!"  type {ty}: {len} witnesses"
  IO.println s!"inner names (rel): {relCount}"
  IO.println s!"wrote {file}; checks: walk = toFlat, types, stepwise = one-shot, bijection, inner names: OK"
  return 0

def runTransact (N M : ℕ) [NeZero N] [NeZero M] (hsize : N + M < 2^64) (file : String) :
    IO UInt32 := do
  let outs ← IO.ofExcept (PP.Export.Transact.outputVars N M hsize)
  run s!"transact_{N}x{M}" (PP.Export.Transact.ops N M hsize) outs
    (PP.Export.Transact.numInputs N M) (topTable N M) ["contextSquared"]
    (fun ty sub pos => if ty = s!"ValueConservation({N},{M})" then vcRel N M sub pos else none) file

/-- `Deposit.circom` components, in order. -/
def depositTable : Array (String × String) :=
  #[("main.valueRangeCheck", "Num2Bits(128)"), ("main.tokenIdRangeCheck", "Num2Bits(160)"),
    ("main.precommitmentHasher", "Poseidon(4)"), ("main.labelHasher", "Poseidon(2)"),
    ("main.commitmentHasher", "Poseidon(2)")]

/-- `Ragequit.circom` components, in order. -/
def ragequitTable : Array (String × String) :=
  #[("main.tokenIdRangeCheck", "Num2Bits(160)"), ("main.keystoreDepthRange", "Num2Bits(6)"),
    ("main.keystoreDepthCheck", "LessEqThan(6)"), ("main.authDigestHasher", "Poseidon(2)"),
    ("main.keyLeaf", "KeystoreLeaf"), ("main.authorizationProof", "BinaryMerkleRoot(18)"),
    ("main.noteAddrHasher", "Poseidon(2)"), ("main.noteCommitment", "NoteCommitment"),
    ("main.nullifierHasher", "Poseidon(2)")]

end PP.Export.Origins

def main (args : List String) : IO UInt32 := do
  if args[0]? = some "deposit" ∨ args[0]? = some "ragequit" then
    let file := args[1]?.getD s!"build-artifacts/origins/{args[0]!}.origins.tsv"
    if args[0]! = "deposit" then
      let outs ← IO.ofExcept PP.Export.Deposit.outputVars
      return ← PP.Export.Origins.run "deposit" PP.Export.Deposit.ops outs
        PP.Export.Deposit.numInputs PP.Export.Origins.depositTable ["contextSquared"]
        (fun _ _ _ => none) file
    else
      let outs ← IO.ofExcept PP.Export.Ragequit.outputVars
      return ← PP.Export.Origins.run "ragequit" PP.Export.Ragequit.ops outs
        PP.Export.Ragequit.numInputs PP.Export.Origins.ragequitTable []
        (fun _ _ _ => none) file
  let some N := args[0]? >>= String.toNat? | do IO.eprintln "usage: <N> <M> [file]"; return 1
  let some M := args[1]? >>= String.toNat? | do IO.eprintln "usage: <N> <M> [file]"; return 1
  let file := args[2]?.getD s!"build-artifacts/transact_{N}x{M}/transact_{N}x{M}.origins.tsv"
  let r := PP.Export.Origins.runTransact
  match N, M with
  | 1, 1 => r 1 1 (by decide) file
  | 1, 2 => r 1 2 (by decide) file
  | 1, 3 => r 1 3 (by decide) file
  | 1, 4 => r 1 4 (by decide) file
  | 1, 5 => r 1 5 (by decide) file
  | 2, 1 => r 2 1 (by decide) file
  | 2, 2 => r 2 2 (by decide) file
  | 2, 3 => r 2 3 (by decide) file
  | 2, 4 => r 2 4 (by decide) file
  | 2, 5 => r 2 5 (by decide) file
  | 3, 1 => r 3 1 (by decide) file
  | 3, 2 => r 3 2 (by decide) file
  | 3, 3 => r 3 3 (by decide) file
  | 3, 4 => r 3 4 (by decide) file
  | 3, 5 => r 3 5 (by decide) file
  | 4, 1 => r 4 1 (by decide) file
  | 4, 2 => r 4 2 (by decide) file
  | 4, 3 => r 4 3 (by decide) file
  | 4, 4 => r 4 4 (by decide) file
  | 4, 5 => r 4 5 (by decide) file
  | 5, 1 => r 5 1 (by decide) file
  | 5, 2 => r 5 2 (by decide) file
  | 5, 3 => r 5 3 (by decide) file
  | 5, 4 => r 5 4 (by decide) file
  | 5, 5 => r 5 5 (by decide) file
  | _, _ => do IO.eprintln "N and M must be in 1..5"; return 1
