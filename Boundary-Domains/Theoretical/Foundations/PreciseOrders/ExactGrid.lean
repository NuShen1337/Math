import Theoretical.Foundations.Tables.Edge
import Theoretical.Foundations.Tables.Amplification

/-! # The attained score grid, including arbitrary integer targets -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Filter Topology Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ENat

variable {V : Type*} {E : V → V → Prop} {d b c : ℕ}
variable {z ε t : ℝ} {P Q : Square d} {F : Coeff}

theorem fixed_grid [Fintype V] (F : Coeff) (E : V → V → Prop) (d : ℕ) (hz : 0 ≤ z) :
    ∃ T : Table V d, Fits F E z T ∧ score T = optimum F E d z ∧
      ∃ n : ℕ, n ≤ Fintype.card V * d ∧ optimum F E d z = (n:ℝ)/d := by
  obtain ⟨T,hT,he⟩ := optimum_attained F E d hz
  exact ⟨T,hT,he,totalRank T,totalRank_le T,he.symm⟩

theorem integer_grid [Fintype V] (q : ℤ) (he : 0 ≤ ε) (ht : d*ε < 1) :
    Reaches F E z ((q:ℝ)-ε) d ↔ Reaches F E z q d := by
  constructor
  · rintro ⟨hd,T,hT,hs⟩
    refine ⟨hd,T,hT,?_⟩
    by_cases h : 0 ≤ q
    · have hh : (q:ℝ) = (q.toNat:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg h).symm
      rw [hh] at hs ⊢
      exact grid_lock hd ht T hs
    · have h' : (q:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
      exact h'.trans (score_nonneg T)
  · exact fun h => h.relax le_rfl (sub_le_self _ he)

end BoundaryDomains.OrderAudit
