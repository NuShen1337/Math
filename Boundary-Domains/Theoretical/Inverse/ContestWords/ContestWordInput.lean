import Theoretical.Inverse.ContestWords.PrintCertificate
import Theoretical.Inverse.ContestWords.PrintQuestions
import Theoretical.Inverse.ContestWords.EffectiveInner
import Theoretical.Inverse.PrintLanguage.EdgeWords

/-! # Computability of the contest word including all checks -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Payment Effective
variable {C : Contest} {L : ℕ → Contest}

theorem contest_computable (h : ContestData L) :
    Computable (fun i => contestWord (L i)) := by
  have he := edge_words (p:=fun i => inside (L i)) h.labels (inside_run h)
  have hm := spell_append (compute_shifts (slots_run h).computable)
    (compute_squares h.labels.computable)
  have ht := spell_append (spell_append hm (compute_questions h)) he
  exact compute_compose (xs:=fun i => contestTests (L i))
    (spell_append ht (compute_certificates h)) (.const 0)

end BoundaryDomains.Counter
