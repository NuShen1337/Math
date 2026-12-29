import Theoretical.Bounds.CongruenceSeries.IntegralDefect

/-! # Opposite signs in a common congruence class -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem half_multiple {A B : Mat s} (ha : vanishes p (2*k) (A-1))
    (hb : vanishes p (2*k) (B-1)) :
    ModZero p k ((2 : ℂ)⁻¹ • (embedReal A + -embedReal B)) := by
  intro i j
  obtain ⟨x,hx,he⟩ := ha i j
  obtain ⟨y,hy,hf⟩ := hb i j
  simp only [Matrix.sub_apply, Nat.cast_mul, Nat.cast_ofNat] at he hf
  refine ⟨(k:ℝ)*(x-y),⟨x-y,hx.sub hy,rfl⟩,?_⟩
  have hz : (2:ℝ)⁻¹ * (A i j + -B i j) = k*(x-y) := by linarith
  simpa only [embedReal, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.neg_apply,
    map_apply, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_neg,
    Complex.ofReal_ofNat] using congrArg Complex.ofReal hz

theorem mod_cells {f : Letter V b k → Mat s}
    (h : ∀ a, f a ∈ level p (2*k) s) (i : V) (j : Slot b k) :
    ModZero p k (cells (signs f) i j) := by
  exact half_multiple (h (i,j,false)).2.2 (h (i,j,true)).2.2

end BoundaryDomains.Bounds.Capacity
