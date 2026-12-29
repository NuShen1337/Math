import Statement.Bounds.EdgeCapacity.ReadingData
import Theoretical.Bounds.Expansion.PaddingCount

/-! # The integer frame size and the scale in the open unit interval -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

variable [Fintype V]

theorem choose_setup (G : V → V → Prop) (b k : ℕ) :
    ∃ n t, Setup G b k n t := by
  obtain ⟨n,r,hr,he⟩ := padded_size G b k
  exact ⟨n,r^2,he,r,rfl,hr⟩

theorem Setup.large (h : Setup G b k n t) : 36 ≤ t ∧ (16*k)^2 < t := by
  obtain ⟨r,rfl,hr⟩ := h.square
  exact ⟨by nlinarith, Nat.pow_lt_pow_left (by omega) (by decide)⟩

theorem Setup.scale (h : Setup G b k n t) (hk : 0 < k) :
    0 < delta t k ∧ delta t k < 1 := by
  have ht : 0 < t := lt_of_lt_of_le (by decide) h.large.1
  have he : (16*(k:ℝ))^2 < t := by exact_mod_cast h.large.2
  unfold delta
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
  nlinarith

end BoundaryDomains.Bounds.Capacity
