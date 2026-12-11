# Privacy Pools v2 circuits: a formally verified copy

> [!WARNING]
> **Experimental work. Do not rely on it as an audit or as a security guarantee.** The
> specification that the proof is checked against was reviewed only by the repository owner, not
> by an expert in the protocol or in formal verification. If the specification misses or
> misstates a property, the proof says nothing about that property.

A line-by-line copy of the Privacy Pools v2 zero-knowledge circuits
([`privacy-pools-v2-monorepo`](https://github.com/0xbow-io/privacy-pools-v2-monorepo)) in
[CLean](https://github.com/Verified-zkEVM/clean) (Lean 4), with a machine-checked proof that the
copy satisfies a specification written without access to the circuit code, and tests that tie the
copy to the circuits deployed on seven EVM chains.

**Result.** For all 27 deployed circuits (Deposit, Ragequit, and Transact at every size from 1x1 to
5x5, the 25 sizes covered by one proof), the Lean copy satisfies every guarantee of the
specification, with no hypotheses and only Lean's three standard axioms; honest inputs are
accepted, and outputs are determined by inputs. Each of the 27 deployed constraint files accepts
the same assignments as the copy, up to named helper wires and one sign convention ("exact after
adjustment"); this link is tested with one tool, not proved. Nothing was found wrong with the
circuits. The summary is in [REPORT.md](REPORT.md).

**Who made this.** The specification, the Lean copy, the proofs, the comparison with the deployed
circuits, the reviews and the reports were produced by AI agents (Anthropic's Claude models), run
and directed by the repository owner. What the Lean kernel checks is the proof. Nothing in the
specification, the comparison scripts or the reports has had an independent human audit. The owner
approved the plain-English specification before it was frozen
([`statement/STATEMENT.md`](statement/STATEMENT.md) is that text, edited for publication).

**The specification** was written from the contracts, the SDK and the protocol documents, without
access to the circuit code, and frozen before the top theorem was proved. In tool output and file
names, `statement-v1` (`961cd6e`) names it. For publication only comments were reworded in the
Lean files.

## What is proved, tested and trusted

| | What | Where |
|---|---|---|
| **Proved** (Lean) | `PP.Top.top`: if the copy's constraints hold for a Deposit, a Ragequit or a Transact of any size 1x1 to 5x5, items 1 to 14 of the specification hold for the public values in verifier order. `PP.Top.top_sequences`: over any sequence of operations, per token the pool never pays out more than was paid in, no label is charged more than its deposit, and a transact spends only approved labels, unless two named values collide under Poseidon. Completeness, determined outputs, and refutation of seeded bugs. | `PP/`, `statement/` |
| **Tested** | All 27 deployed `.r1cs` files rebuild byte-identically from the pinned sources; all 27 keys verify against them and the public powers-of-tau file; the live verifiers on Ethereum, Citrea, BNB Chain, Optimism, Base, Arbitrum and Robinhood Chain carried exactly those keys when read (30 Nov and 1 Dec 2026). Copy against deployed file: exact after adjustment, all 27. | `match/`, `tools/` |
| **Trusted** | Groth16 on BN254 and the trusted setup; the Lean kernel; CLean's compiler to `.r1cs`; Circom and snarkjs; the comparison tool in `tools/`; Poseidon (no collision among values a sequence names); the contract assumptions listed in `statement/properties.md` and `statement/ASSUMPTIONS.md`; that the admin does not replace the keystore, verifiers or code. | |

## Target

| Item | Value |
|---|---|
| Circuits | `privacy-pools-v2-monorepo` tag `v1.0.2` (`1ee57b03a7a6a26a4bb70e9b3b49a4ca7fe2f6da`), `packages/circuits/circuits/templates/{Deposit,Ragequit,Transact}.circom` and `templates/helpers/{NoteCommitment,KeystoreLeaf,ValueConservation}.circom`; `@zk-kit/binary-merkle-root.circom` 2.0.0; circomlib 2.0.5 |
| Deployed (27) | `deposit`; `ragequit` = `Ragequit(18)`; `transact_NxM` = `Transact(N, M, 22, 18, 18)` for N, M in 1..5 |
| Lean | `leanprover/lean4:v4.35.0`, Mathlib `56a00585`, CLean `71cd9a32` (pinned in `lake-manifest.json`) |

## Reproduce

Needs [elan](https://github.com/leanprover/elan), git, Python 3 and a network connection (`lake`
fetches Mathlib and CLean). From the repository root:

```bash
lake exe cache get              # prebuilt Mathlib
python3 tools/check-proof.py    # the proof
python3 tools/check-export.py   # the copy is the file that was compared
```

`check-proof.py` builds everything (`lake build PP PPStatement`), fails on any `sorry`, `axiom`
declaration or kernel-check bypass, and checks that every theorem listed in `PP/Axioms.lean`
depends only on `propext`, `Classical.choice` and `Quot.sound`, and that the specification imports
nothing from the proof or CLean. Its last three lines must be `axioms: 61 of 61 theorems checked, ok`,
`firewall: ok` and `PASS` (the 61 are 60 theorems and one smoke test of the check).

`check-export.py` compiles the copy of Deposit, Ragequit and Transact 1x1 to `.r1cs` and checks
that each file has the sha256 recorded for the copy in `match/results/final-match/`, and that the
table rebuilt from the per-circuit logs equals `TABLE.md` there. It ends with `PASS`.

Measured from a fresh clone on an 8-thread x86-64 Linux machine with 30 GB of memory, while
another build was running on it: download 2.5 minutes, `check-proof.py` 24 minutes,
`check-export.py` 2 minutes; largest Lean process 11.9 GB of memory; 8.5 GB of disk in `.lake`.

The comparison with the deployed circuits is not rerun by these commands.
[`match/REPORT.md`](match/REPORT.md) names the command behind each file in `match/results/` and,
in its last section, what a rerun needs.

## Repository layout

| Path | Contents |
|---|---|
| [`statement/`](statement/) | The specification ("statement"), a separate Lean package that imports only Mathlib and also builds alone; [`STATEMENT.md`](statement/STATEMENT.md) is the plain-English version |
| `PP/Circuit/` | The copy: `Deposit`, `Ragequit`, `Transact` and their helpers; [`docs/mirror-map.md`](docs/mirror-map.md) maps every Circom line to its Lean line |
| `PP/Main.lean`, `PP/Top/` | The top theorem's statement, and its proof (`PP.Top.top` in `PP/Top/Main.lean`) |
| `PP/Determined.lean`, `PP/Vectors.lean`, `PP/Mutants/` | Outputs are determined by inputs; Poseidon test vectors; seeded bugs refuted in Lean |
| `PP/Export/`, `PP/Axioms.lean` | Compiles the copy to `.r1cs` and exports its wire origins; `#print axioms` for every theorem the result rests on |
| [`match/`](match/), `tools/` | The comparison with the deployed circuits: [`REPORT.md`](match/REPORT.md) (evidence), `results/` (raw outputs), `Mutants/` (seeded bugs run concretely); the scripts are `tools/match-*` |

## Known limits

- **No independent human audit.** Only the proof is machine-checked (see "Who made this").
- **The link from the copy to the deployed circuits is tested, not proved**, and rests on one
  comparison tool with self-tests and planted-difference controls.
- **The contracts are assumed, not verified.** The specification names what it assumes of them
  (K1 to K23, S1 to S10), each with file and line. Stellar, the SDK and privacy are not covered.
- **The admin's powers are outside the claims**: the upgrader role can replace the keystore, the
  verifiers and the code. The live verifiers were read on 30 Nov and 1 Dec 2026.

The rest (the context is bound by the verifier key and only tested; Poseidon; seeded bugs the
specification cannot tell apart; what was not examined) is in [REPORT.md](REPORT.md), sections 4 to 6.

## License

GPL v3.0 or later ([LICENSE](LICENSE)); third-party material is listed in [NOTICE](NOTICE).
`PP/Circuit/` transcribes the Privacy Pools v2 circuits (GPL-3.0-or-later), circomlib comparators
(GPL-3.0) and zk-kit's `binary-merkle-root.circom` (MIT). CLean (MIT) and Mathlib (Apache 2.0) are
fetched at build time and not included.
