import Theoretical.Foundations.Tables.Compactness

/-! # Cost comparisons that preserve physical order -/

noncomputable section
namespace BoundaryDomains

open Filter Topology
open scoped ENat

variable {V : Type*} [Fintype V] {E : V → V → Prop}
variable {τ z w : ℝ} {F H : Coeff} {b d : ℕ}

theorem cost_le_of_transfer
    (h : ∀ d, Reaches H E w τ d → Reaches F E z τ d) :
    cost F E z τ ≤ cost H E w τ := by
  classical
  conv_rhs => unfold cost
  split
  · rename_i g
    exact (h _ (Nat.find_spec g)).cost_le
  · exact le_top

theorem cost_complex_le (F : Coeff) (E : V → V → Prop) (z τ : ℝ) :
    cost .complex E z τ ≤ cost F E z τ := by
  refine cost_le_of_transfer ?_
  rintro d ⟨hd,P,hp,hs⟩
  exact ⟨hd,P,hp.extend (fun _ _ => trivial),hs⟩

theorem order_of_window_budget (hf : ∀ z : ℝ, 0 < z → cost F E z τ ≤ b) :
    ∃ d : ℕ, d ≤ b ∧ ∀ z : ℝ, 0 < z → Reaches F E z τ d := by
  induction b with
  | zero =>
    obtain ⟨d,hle,hd,_⟩ := cost_le_iff.mp (hf 1 zero_lt_one)
    omega
  | succ b ih =>
    by_cases ha : ∀ z : ℝ, 0 < z → Reaches F E z τ (b+1)
    · exact ⟨b+1,le_rfl,ha⟩
    push Not at ha
    obtain ⟨u,hu,hmiss⟩ := ha
    have hl : ∀ z : ℝ, 0 < z → cost F E z τ ≤ b := by
      intro z hz
      obtain ⟨d,hd,hr⟩ := cost_le_iff.mp (hf (min z u) (lt_min hz hu))
      rcases Nat.eq_or_lt_of_le hd with rfl | hlt
      · exact (hmiss (hr.relax (min_le_right z u) le_rfl)).elim
      · exact cost_le_iff.mpr ⟨d,Nat.le_of_lt_succ hlt,hr.relax (min_le_left z u) le_rfl⟩
    obtain ⟨d,hd,hr⟩ := ih hl
    exact ⟨d,Nat.le_succ_of_le hd,hr⟩

end BoundaryDomains
