import Statement.Inverse.Processor.Registers
import Theoretical.Inverse.Dimension.RankCalculus

/-! # The right support gives a projection without losing the coefficient field -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

theorem support_product (D : Scale R) (A B : R) : D.rk (D.rs A*B) ≤ D.rk (A*B) := by
  apply D.rank_le (D.proj _)
  have he := cut_zero (D.fixed (A*B))
  rw [mul_assoc] at he
  have hh := D.kills _ _ he
  rwa [← mul_assoc,mul_sub,mul_one,sub_eq_zero,eq_comm] at hh

theorem right_correct (D : Scale R) (X : R) :
    D.rk (X-D.rs X) ≤ D.rk (X*star X-X) := by
  have hv := support_product D X (star X-1)
  rw [mul_sub,mul_one,mul_sub,mul_one,← D.rank_star (D.rs X * star X-D.rs X),
    star_sub,star_mul,star_star,sa (D.proj _),D.fixed] at hv
  exact hv

theorem restore_core (hc : Payment.Closed D S) (h : Repairs D S)
    {f : Core → R} (hf : ∀ i, f i ∈ S) (he : ∀ i, D.rk (defectAt f i) ≤ x) :
    ∃ g : Core → R, Valid S g ∧ ∀ i, D.Close x (f i) (g i) := by
  choose W hw hu hr using fun i => h (f (some i)) (hf _)
  let g := basis (D.rs (f keyP)) (W false) (W true)
  refine ⟨g,⟨D.proj _,?_,?_⟩,?_⟩
  · rintro (_|_)
    · exact hu false
    · exact hu true
  · rintro (_|(_|_))
    · exact hc.supports _ (hf _)
    · exact hw false
    · exact hw true
  · rintro (_|(_|_))
    · exact (right_correct _ _).trans (he none)
    · exact (hr _).trans (he (some false))
    · exact (hr _).trans (he (some true))

end BoundaryDomains.Controller
