import Statement.Inverse.DiagramInput.GraphJob
import Statement.Inverse.RewardModel.SlotData
import Statement.Foundations.Experiments.ResidualData

/-! # The canonical witness uses a cyclic list of equal slots -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Payment
variable {f : ℕ → Mark} {T : ℕ → ℕ} {l m j i : ℕ} {g : Core → Square d}
  {e : Finset (Fin n × Fin n)} {G : SimpleGraph (Fin n)} {P Z W : Square d} {q : Table (Fin n) d}

def stocked [NeZero n] (q : Table (Fin n) d) : Core → Square (d*n) :=
  basis (slotProjection d (0 : Fin n)) (cycleStep d n) (Residual.reflect (bank q))

def firstPart (q : Table (Fin n) d) (k : ℕ) : Table (Fin n) d :=
  fun i => if i.val<k then q i else 0

end BoundaryDomains.Controller
