import PP.Basic
import PP.Circuit.NoteCommitment
import PP.Circuit.Deposit
import PP.Circuit.KeystoreLeaf
import PP.Circuit.BinaryMerkleRoot
import PP.Circuit.Comparators
import PP.Circuit.Ragequit
import PP.Circuit.ValueConservation
import PP.Circuit.TransactSoundness
import PP.Circuit.TransactCompleteness
import PP.Determined
import PP.Top.Path
import PP.Top.Deposit
import PP.Top.TransactSound
import PP.Top.Ragequit
import PP.Top.TransactComplete
import PP.Top.Main
import PP.Vectors
import PP.Mutants.RagequitFlags
import PP.Mutants.TransactCaught

/-! Every theorem the result rests on is listed here with a `#print axioms` line.
`tools/check-proof.py` reads this file's output. -/

#print axioms PP.gate_smoke

-- NoteCommitment: local theorems
#print axioms PP.NoteCommitment.soundness
#print axioms PP.NoteCommitment.completeness
#print axioms PP.NoteCommitment.circuit

-- Deposit: local theorems
#print axioms PP.Deposit.soundness
#print axioms PP.Deposit.completeness

-- KeystoreLeaf: local theorems
#print axioms PP.KeystoreLeaf.soundness
#print axioms PP.KeystoreLeaf.completeness
#print axioms PP.KeystoreLeaf.circuit

-- BinaryMerkleRoot (zk-kit): local theorems
#print axioms PP.BinaryMerkleRoot.soundness
#print axioms PP.BinaryMerkleRoot.completeness
#print axioms PP.BinaryMerkleRoot.circuit

-- circomlib LessThan / LessEqThan with an assumption-free description (used by ValueConservation)
#print axioms PP.Comparators.LessThan.circuit
#print axioms PP.Comparators.LessEqThan.circuit
#print axioms PP.Comparators.LessEqThan.spec_le

-- Ragequit: local theorems
#print axioms PP.Ragequit.soundness
#print axioms PP.Ragequit.completeness

-- ValueConservation: local theorems
#print axioms PP.ValueConservation.soundness
#print axioms PP.ValueConservation.completeness
#print axioms PP.ValueConservation.circuit

-- Transact (generic in nInputs, mOutputs and the depths): local theorems
#print axioms PP.Transact.soundness
#print axioms PP.Transact.completeness

-- Outputs determined by the inputs, at the level of constraints
#print axioms PP.Deposit.outputs_determined
#print axioms PP.Ragequit.outputs_determined
#print axioms PP.Transact.outputs_determined

-- The parts of the top theorem, against the statement in ./statement
#print axioms PP.Top.nodeAt_eq_climb
#print axioms PP.Top.pathOf_realizable
#print axioms PP.Top.Deposit.d1
#print axioms PP.Top.Deposit.d2
#print axioms PP.Top.transactSound
#print axioms PP.Top.Ragequit.ragequitSound
#print axioms PP.Top.Ragequit.r4
#print axioms PP.Top.TransactComplete.t10

-- The top theorem and its join to the sequence claims P1-P3
#print axioms PP.Top.top
#print axioms PP.Top.top_sequences

-- No under-constraint, derived from the top theorem
#print axioms PP.Top.d3
#print axioms PP.Top.t11
#print axioms PP.Top.r5

-- Poseidon vectors against circomlibjs 0.1.7
#print axioms PP.Vectors.h1_0
#print axioms PP.Vectors.h1_1
#print axioms PP.Vectors.h1_big
#print axioms PP.Vectors.h2_1_2
#print axioms PP.Vectors.h2_0_0
#print axioms PP.Vectors.h2_big_7
#print axioms PP.Vectors.h3_1_2_3
#print axioms PP.Vectors.h3_tag_5_1700000000
#print axioms PP.Vectors.h4_1_2_3_4
#print axioms PP.Vectors.h4_11_22_33_0

-- Ragequit mutants (seeded bugs)
#print axioms PP.Mutants.Ragequit.copy_ops
#print axioms PP.Mutants.Ragequit.copy_output
#print axioms PP.Mutants.Ragequit.RAcceptsM_copy
#print axioms PP.Mutants.Ragequit.depth6_caught
#print axioms PP.Mutants.Ragequit.nullifier_caught
#print axioms PP.Mutants.Ragequit.token160_sound

-- Transact mutants (flagged copy; all flags = the copy by rfl)
#print axioms PP.Mutants.Transact.copy_ops
#print axioms PP.Mutants.Transact.TAccepts_copy
#print axioms PP.Mutants.Transact.inherit_caught
#print axioms PP.Mutants.Transact.range128_caught
#print axioms PP.Mutants.Transact.perLabel_caught
#print axioms PP.Mutants.Transact.tokenCons_caught
#print axioms PP.Mutants.Transact.leafTag_caught
