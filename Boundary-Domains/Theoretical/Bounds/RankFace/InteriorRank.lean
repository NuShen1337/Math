import Theoretical.Bounds.RankFace.SmallVariation
import Theoretical.Bounds.RankFace.BoxPerturb
import Theoretical.Bounds.RankFace.VariationSpace

/-! # The dimension of the moving spectral subspace -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem interior_rank (f : Square d →ₗ[ℝ] Z) (hL : 1 ≤ L) :
    ∃ A : Square d, 0 ≤ A ∧ A ≤ L • (1 : Square d) ∧ f A = f 1 ∧
      A.trace.re ≤ d ∧ (A*(L • (1 : Square d)-A)).rank^2 ≤ finrank ℝ Z := by
  obtain ⟨A,⟨ha,hu,hf⟩,hd,ht⟩ := box_minimum f hL
  refine ⟨A,ha,hu,hf,hd,?_⟩
  by_contra! h
  obtain ⟨X,_,hz,hn,Y,hy,hx⟩ := interior_variation f h
  obtain ⟨t,ht',h₁,h₂,h₃,h₄⟩ := small_variation ha hu hy hx
  have hv := extreme_line f ht hf (Y:=t • X) (by rw [map_smul,hz,smul_zero]) h₁ h₂ h₃ h₄
  exact smul_ne_zero ht'.ne' hn hv

end BoundaryDomains.Bounds.Budget
