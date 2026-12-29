import Theoretical.Inverse.ArenaTransfer.GroupedSums
import Theoretical.Foundations.GamePerfect.MatrixVanishing

/-! # Perfect finite-order answers for all labels of the expanded game -/

noncomputable section
namespace BoundaryDomains.Controller

open Matrix Finset Saturation Payment Reader Effective
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {m n d k : ℕ} {G : Arena m n} {H : Games} {f : ℕ → ℕ}

variable {P : Square d} {g : Fin (m*n) → Square d}
variable {M : Strategy m n d} {U : Block ℂ d k}

theorem perfect_row_entries (hm : Measurement M)
    (hr : ∀ x y a b, G.rejects x y a b → M x a * M y b = 0) :
    Perfect (expandedGame G) (labelEntries M) := by
  constructor
  · exact fun i => (hm.clique (source i)).proj _
  · intro x
    rw [question_sum G (labelEntries M)]
    simpa only [labelEntries,source_entry,response_entry] using hm.full x
  · rintro ⟨i,j⟩ h
    obtain ⟨hlt,hq⟩ := (inside_question G i j).mp h
    have hn : response i ≠ response j := by
      intro he
      exact hlt.ne ((entry_decode i).symm.trans (by rw [hq,he,entry_decode]))
    change M (source i) (response i) * M (source j) (response j) = 0
    rw [← hq]
    exact (hm.clique _).orth _ _ hn
  · rintro ⟨i,j⟩ h
    exact hr _ _ _ _ ((cross_test G i j).mp h).2

theorem expanded_perfect (hp : G.perfect) :
    ∃ d, 0 < d ∧ ∃ g : Fin (m*n) → Square d, Perfect (expandedGame G) g := by
  obtain ⟨d,hd,M,hM,hr⟩ := Arena.perfect_rows hp
  exact ⟨d,hd,labelEntries M,perfect_row_entries hM hr⟩

end BoundaryDomains.Controller
