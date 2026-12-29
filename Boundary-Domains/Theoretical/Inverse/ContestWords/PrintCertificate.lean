import Statement.Inverse.CounterCode.ContestRows
import Theoretical.Inverse.ContestWords.EffectiveSlots
import Theoretical.Inverse.PrintLanguage.CommonWords

/-! # Computing all four fields of each certificate -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Payment Effective
variable {C : Contest} {L : ℕ → Contest}

theorem certificate_word (h : ContestData L) :
    Computable (fun z : ℕ × ℕ × ℕ => phrase (cert (L z.1) z.2.1 z.2.2)) := by
  have hn := h.labels.computable
  have ha : Computable (fun z : ℕ × ℕ × ℕ => 2*((L z.1).labels+2)) :=
    Primrec.nat_mul.to_comp.comp (.const 2)
      (Primrec.nat_add.to_comp.comp (hn.comp .fst) (.const 2))
  exact Computable.list_append.comp (compute_digits (Computable.fst.comp Computable.snd)
    (Computable.snd.comp Computable.snd) (compute_three (slot_run h)) ha)
    (.const [Action.certify])

theorem compute_certificates (h : ContestData L) :
    Computable (fun i => spell (pairRows (L i).labels (crosses (L i)) (cert (L i)))) := by
  exact compute_pairs (p:=fun i => crosses (L i)) (f:=fun i => cert (L i))
    h.labels.computable h.cross (certificate_word h)

end BoundaryDomains.Counter
