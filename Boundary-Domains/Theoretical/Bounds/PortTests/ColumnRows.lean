import Statement.Bounds.Bridge.PortColumnData
import Theoretical.Bounds.MarkedFrames.ColumnInner
import Theoretical.Bounds.Weights.GramLower

/-! # Column and trace identities for constructing a frame from scalar data -/

noncomputable section
namespace BoundaryDomains.Bounds.Port

open Matrix Finset Worst Anchor Bridge Weighted
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {r m n k : ℕ} {G : Test V 2 21} {H : Test (V × Fin r) (2*r) (2*r-1+20)}
variable {x : V → Block ℝ n r} {g : V × Fin r → Space m} {Φ e a t : ℝ}
variable {B : Block ℝ k k} {d : ℝ} {w : Fin k → Fin k → ℕ}
  {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

theorem unit_columns (hx : ∀ u, (x u)ᴴ * x u = 1) (u : V × Fin r) :
    ‖splitFrame x u‖ = 1 :=
  column_unit (hx _) _

theorem frame_entry (x : V → Block ℝ n r) (u v : V × Fin r) :
    targetGram (splitFrame x) u v = ((x u.1)ᴴ * x v.1) u.2 v.2 :=
  column_inner _ _ _ _

theorem bundle_entry (g : V × Fin r → Space m) (u v : V) (i j : Fin r) :
    ((bundle g u)ᴴ * bundle g v) i j = ⟪g (u,i),g (v,j)⟫_ℝ :=
  (column_inner _ _ _ _).symm

theorem sum_diagonal (g : V × Fin r → Space m) (u v : V) (e : ℝ)
    (ht : ∀ i, 1-e ≤ ⟪g (u,i),g (v,i)⟫_ℝ) :
    (r:ℝ)*(1-e) ≤ pair 1 ((bundle g u)ᴴ * bundle g v) := by
  have h := sum_le_sum (s := univ) (fun i _ => ht i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold pair
  rw [conjTranspose_one,one_mul]
  change (r:ℝ)*(1-e) ≤ ∑ i : Fin r, ((bundle g u)ᴴ * bundle g v) i i
  simpa only [bundle_entry] using h

theorem error_valid (H : Test (V × Fin r) (2*r) (2*r-1+20)) (he : 0 ≤ e) :
    deltaOK H (tolerance H e) := by
  intro u v _
  unfold tolerance
  rw [← H.fixed_symm u v]
  cases H.fixed u v <;> simp [he]

theorem error_small (H : Test (V × Fin r) (2*r) (2*r-1+20)) (he : e ≤ 1)
    (u v : V × Fin r) : tolerance H e u v ≤ 1 := by
  unfold tolerance
  split <;> linarith

theorem read_tolerance (H : Test (V × Fin r) (2*r) (2*r-1+20)) (e h : ℝ) :
    readError h (tolerance H e) = tolerance H (12 * e / h) := by
  funext u v
  cases hh : H.fixed u v <;> simp [tolerance,readError,hh]

theorem scale_tolerance (H : Test (V × Fin r) (2*r) (2*r-1+20)) (e a : ℝ) :
    (fun u v => a * tolerance H e u v) = tolerance H (a * e) := by
  funext u v
  cases hh : H.fixed u v <;> simp [tolerance,hh]

end BoundaryDomains.Bounds.Port
