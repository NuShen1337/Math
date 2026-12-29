import Statement.Inverse.DiagramInput.GraphBank
import Theoretical.Inverse.Printer.KeptCount
import Theoretical.Inverse.RewardModel.ReadCell

/-! # Exact compression and translation back to a vertex slot -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Payment Fin.NatCast
variable {f : ℕ → Mark} {T : ℕ → ℕ} {l m j i : ℕ} {g : Core → Square d}
  {e : Finset (Fin n × Fin n)} {G : SimpleGraph (Fin n)} {P Z W : Square d} {q : Table (Fin n) d}

theorem look_stock [NeZero n] (h : ∀ i, IsProjection (q i)) (i : Fin n) :
    look (stocked q) i.val=place 0 (q i) := by
  unfold look
  rw [lens_sensor]
  exact read_cell h i

theorem move_place [NeZero n] (X : Square d) (i : Fin n) :
    cycleStep d n ^ i.val * place 0 X * star (cycleStep d n ^ i.val)=place i X := by
  have hi : (↑i.val : Fin n)=i := Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt i.isLt])
  rw [place,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (star _),
    star_eq_conjTranspose,← conjTranspose_mul,cycle_power,hi,place]

theorem portion_stock [NeZero n] (h : ∀ i, IsProjection (q i)) (i : Fin n) :
    portion (stocked q) i.val=place i (q i) := by
  rw [portion,look_stock h]
  exact move_place _ _

theorem place_small (i : Fin n) (hx : ‖X‖ ≤ s) : ‖place i X‖ ≤ s := by
  have he : place i X=amplify n X*slotProjection d i := by
    rw [slotProjection,← Matrix.mul_assoc,amplified_slot,place]
  rw [he]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (slot_isProjection d i).norm_le_one).trans (repeat_small n hx))

end BoundaryDomains.Controller
