import Theoretical.Inverse.ContestWords.SumSlots
import Theoretical.Inverse.PrintLanguage.TestBlocks
import Statement.Inverse.CounterCode.ContestRows

/-! # Each enumerated certificate names its own slot -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Payment Effective
variable {C : Contest} {L : ℕ → Contest}

theorem mem_certs (x : Request) (C : Contest) :
    x ∈ pairRows C.labels (crosses C) (cert C) ↔
      ∃ a : C.game.cross, x=certRow C.game a := by
  rw [mem_pairs]
  constructor
  · rintro ⟨_,_,_,_,⟨a,ha,rfl,rfl⟩,rfl⟩
    refine ⟨⟨a,ha⟩,?_⟩
    have he : slot C a.1.val a.2.val=(C.game.check ⟨a,ha⟩).val := slot_check C ⟨a,ha⟩
    rw [cert,he]
    rfl
  rintro ⟨a,rfl⟩
  refine ⟨_,a.val.1.isLt,_,a.val.2.isLt,⟨a.val,a.property,rfl,rfl⟩,?_⟩
  rw [cert,slot_check]
  rfl

end BoundaryDomains.Counter
