import Theoretical.Bounds.ColumnPlacement.ColumnRange

/-! # Transporting the edge bound along placed columns -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem edge_push (hp : IsProjection P) (ha : P * A = A) (hb : Q * B = B)
    (hna : ‖A‖ ≤ 1) (hnb : ‖B‖ ≤ 1) (hc : ‖P * Q‖ ≤ r) : ‖Aᴴ * B‖ ≤ r := by
  have h := congrArg Matrix.conjTranspose ha
  rw [conjTranspose_mul,hp.hermitian] at h
  have he : Aᴴ * (P*Q) * B = Aᴴ * B := by rw [← mul_assoc,h,mul_assoc,hb]
  rw [← he]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hnb).trans ?_)
  rw [← l2_opNorm_conjTranspose A] at hna
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hna).trans hc)

theorem placed_cross {m : V → ℕ} {W : Bases m s} {T : Finset (Fin s)} {R : Table V s}
    (hp : Fits F G r R) (hw : ∀ i, (W i)ᴴ * W i = 1) (hv : ∀ i, R i * W i = W i)
    (a : Allocation k b T m) (e : Edge G) (i j : Slot b k) :
    ‖cross (placed W a) e i j‖ ≤ r := by
  exact edge_push (hp.proj e.val.1) (placed_range hv a _ _) (placed_range hv a _ _)
    (placed_norm hw a _ _) (placed_norm hw a _ _) (hp.edge _ _ e.property)

end BoundaryDomains.Bounds.Capacity
