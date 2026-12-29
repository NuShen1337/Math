import Theoretical.Inverse.LayerPrice.CarryValue
import Theoretical.Inverse.LayerPrice.ChargeTrace
import Theoretical.Inverse.MatrixDimension.MatrixModel

/-! # A payment projection on a layer with rational clock coefficient -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem complement (h : IsProjection X) : IsProjection (1-X) :=
  matrix_proj.mp (matrix_proj.mpr h).one_sub

theorem layer_form {q : ℚ} (h : IsProjection X) :
    missing ((q:ℂ) • (1 : Square d)) X = ((q^2:ℚ):ℂ) • (1-X) := by
  have g := complement h
  rw [missing,Matrix.smul_mul,Matrix.one_mul,Matrix.star_eq_conjTranspose,conjTranspose_smul,
    g.hermitian,star_ratCast,Matrix.smul_mul,Matrix.mul_smul,g.idem,smul_smul,Rat.cast_pow,pow_two]

theorem layer_price {q : ℚ} [NeZero k] (h : IsProjection X) (he : Entries F X)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (ha : ∃ m : ℕ, (k:ℚ)*q^2=m) :
    CanPay F (missing ((q:ℂ) • (1 : Square (d*k))) (amplify k X)) := by
  have hp := map_projection _ (amplify_mul k) (amplify_star k) h
  rw [layer_form hp]
  have hx := pay_copies ha (sq_nonneg _) (by nlinarith : q^2 ≤ 1)
    (complement h) ((Entries.one _).sub he)
  rwa [map_sub,amplified_identity] at hx

end BoundaryDomains.Controller
