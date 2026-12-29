import Paper.Bounds.KernelPacking.SoftSubspace
import Paper.Inverse.Limits.SupportMass

/-! # A packing of the claimed size at the physical order of the assignment -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem small_spectrum [Fintype V] [Nonempty V] (G : V → V → Prop) (Z : Cells V b k s)
    (hb : 0 < b) (hs : 0 < s) (ht : 0 ≤ η) (hk : (k : ℝ)*Real.sqrt η < 1/2) :
    ∃ R : Table V s, Fits .complex G (4*(Fintype.card V : ℝ)*b^2*k*Real.sqrt η) R ∧
      (k : ℝ)/b * (((s - badCount (defect G Z) η : ℕ) : ℝ) / s) ≤ score R := by
  obtain ⟨P,hp,hr,hc⟩ := Program.threshold_range (defect G Z) ht
  have hl := Residual.complement_rank hp
  rw [show s - badCount (defect G Z) η = (1-P).rank by omega]
  exact soft_subspace hb hs ht hk (Residual.complement hp) hc

end BoundaryDomains.Bounds.Capacity
