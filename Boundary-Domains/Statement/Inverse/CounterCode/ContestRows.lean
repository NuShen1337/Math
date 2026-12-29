import Statement.Inverse.CounterCode.CertIndex
import Statement.Inverse.CounterCode.CommonRows

/-! # Labels, question lists, and certificate equations in one row -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

def answers (C : Contest) (j : ℕ) :=
  (List.range C.labels).filter (fun i => decide (C.ownerAt i=j))

def cert (C : Contest) (i j : ℕ) : Request :=
  .certify i j (slot C i j) (2*(C.labels+2))

def questions (C : Contest) :=
  (List.range C.questions).map (fun j => Request.question (answers C j))

def contestTests (C : Contest) :=
  shifts C.slots ++ squares C.labels ++ questions C ++
    pairRows C.labels (inside C) Request.edge ++ pairRows C.labels (crosses C) (cert C)

def contestWord (C : Contest) := composeRow (contestTests C) 0

end BoundaryDomains.Counter
