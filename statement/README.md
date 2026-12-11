# statement: what the Privacy Pools v2 circuits are proved against

`PPStatement` is a Lean 4 package that states what an accepted deposit, transact or ragequit proof
guarantees, and what follows for any sequence of operations. It imports only Mathlib, nothing from
the proof or from CLean. The statement was written from the contracts, SDK and protocol documents
without sight of the circuit.

| File | What it holds |
|---|---|
| `STATEMENT.md` | The statement in plain English: guarantees, assumptions, limits |
| `properties.md` | The full property list with the source of each property, and the contract facts K1 to K12 and S1 to S10 |
| `ASSUMPTIONS.md` | Further assumptions (K13 to K23), where each enters the Lean model, the storage model, admin trust |
| `PPStatement/Statement.lean` | The whole statement as one proposition, `HoldsForSignals` |
| `PPStatement/Basic.lean` | Field, hashes and the note formulas, each with its source |
| `PPStatement/Properties.lean` | One section per proof kind: the numbered properties (D, T, R, X) |
| `PPStatement/Conservation.lean` | P1: over any executed sequence the pool never pays out more than was paid in |
| `PPStatement/ConservationProof.lean` | The proof of P1 from the properties, for every hash |
| `PPStatement/PerLabel.lean` | P2 (no label charged more than deposited) and P3 (only approved labels) |
| `PPStatement/Tree.lean`, `Imt.lean`, `TreeAgree.lean` | The LeanIMT, the contracts' insertion algorithm, and their agreement |
| `PPStatement/Storage.lean` | A state machine of the contracts' storage (trees, roots, keystore, ASP roots) |
| `PPStatement/StorageRefines.lean` | Every run of the storage model is a trace covered by P1 |
| `PPStatement/Mutants.lean` | Wrong circuits, each dropping one property and breaking one claim |
| `PPStatement/Vectors.lean` | Test vectors from the contracts' own tests |
| `ref/` | Public copy of the zk-kit LeanIMT 2.0.1 library (`InternalLeanIMT-2.0.1.sol`) cited by the contract model |

Build: `lake build` in this folder builds the statement on its own; from the repository root it is
built as a dependency of the proof (`lake build PPStatement`).

The Lean code in `PPStatement/` is the frozen statement the proof was done against, unchanged;
only comments were reworded for publication.
