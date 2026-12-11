import PP.Top.Deposit
import PP.Top.TransactSound
import PP.Top.TransactComplete
import PP.Top.Ragequit

/-!
# The top theorem

`PP.Top.top : PP.Main.TopStatement`, i.e. `PPStatement.HoldsForSignals H DSig TSig RSig` for the
copies of Deposit, Ragequit(18) and Transact(n, m, 22, 18, 18) read in `PP/Main.lean`, and its
join to the statement's claims over sequences of operations (`PPStatement.Holds.sequences`: P1 no
net outflow per token, P2 per label, P3 approved charges).
-/

namespace PP.Top

theorem top : PP.Main.TopStatement :=
  ⟨Deposit.d1, Deposit.d2, transactSound, TransactComplete.t10, Ragequit.ragequitSound,
    Ragequit.r4⟩

/-- The top theorem joined to the claims over sequences of operations. -/
theorem top_sequences :
    PPStatement.P1_NoNetOutflow PP.Main.H Deposit.DAccepts TAccepts Ragequit.RAccepts ∧
    PPStatement.P2_PerLabel PP.Main.H Deposit.DAccepts TAccepts Ragequit.RAccepts ∧
    PPStatement.P3_ApprovedCharges PP.Main.H TAccepts :=
  PPStatement.Holds.sequences top

/-! ## No under-constraint, from the top theorem

The statement's derived theorems D3, T11, R5 (`PPStatement/Properties.lean:434-462`), instantiated
with the top theorem: the outputs the pool acts on are determined by the witness and the public
inputs. The constraint-level versions (`PP.{Deposit,Ragequit,Transact}.outputs_determined`,
`PP/Determined.lean`: two satisfying assignments with equal inputs give equal outputs) are proved
from the local soundness theorems and stand beside these. -/

/-- The top theorem, unfolded to the statement's `Holds`. -/
theorem holds : PPStatement.Holds PP.Main.H Deposit.DAccepts TAccepts Ragequit.RAccepts := top

theorem d3 {pub pub' : PPStatement.DepositPublic} {w : PPStatement.DepositWitness}
    (ha : Deposit.DAccepts pub w) (ha' : Deposit.DAccepts pub' w)
    (ht : pub.tokenId = pub'.tokenId) (hv : pub.value = pub'.value) :
    pub.commitment = pub'.commitment :=
  PPStatement.D3_outputDetermined holds.d1 ha ha' ht hv

theorem t11 {n m : ℕ} {pub pub' : PPStatement.TransactPublic n m}
    {w : PPStatement.TransactWitness n m} (hs : PPStatement.DeployedSize n m)
    (ha : TAccepts n m pub w) (ha' : TAccepts n m pub' w) :
    pub.nullifierHashes = pub'.nullifierHashes ∧ pub.outputCommitments = pub'.outputCommitments :=
  PPStatement.T11_outputsDetermined holds.transact.t4 holds.transact.t8 hs ha ha'

theorem r5 {pub pub' : PPStatement.RagequitPublic} {w : PPStatement.RagequitWitness}
    (ha : Ragequit.RAccepts pub w) (ha' : Ragequit.RAccepts pub' w)
    (ho : pub.owner = pub'.owner) (hv : pub.value = pub'.value)
    (ht : pub.tokenId = pub'.tokenId) (hl : pub.label = pub'.label) :
    pub.commitment = pub'.commitment ∧ pub.nullifierHash = pub'.nullifierHash :=
  PPStatement.R5_outputsDetermined holds.ragequit.r2 holds.ragequit.r3 ha ha' ho hv ht hl

end PP.Top
