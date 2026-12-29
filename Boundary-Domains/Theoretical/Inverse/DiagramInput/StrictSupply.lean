import Theoretical.Inverse.DiagramInput.AllSlots
import Theoretical.Inverse.DiagramInput.GraphNumbers

/-! # A common slot construction for all three graph readings -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Payment
variable {f : ℕ → Mark} {T : ℕ → ℕ} {l m j i : ℕ} {g : Core → Square d}
  {e : Finset (Fin n × Fin n)} {G : SimpleGraph (Fin n)} {P Z W : Square d} {q : Table (Fin n) d} {z : ℝ} {L : ℕ → Effective.Graph}

theorem GraphPrint.strict_supply (h : GraphPrint f T L) (F : Coeff) :
    Supplies F (convert true f) T (density F L) 0 := by
  intro i r hr
  exact multiples_stock (h.size i) le_rfl hr (h.words i) le_rfl

theorem GraphPrint.soft_supply (h : GraphPrint f T L) (hs : 0 < s) :
    Supplies .complex (convert true f) T (capacity L) s := by
  intro i r hr
  exact multiples_stock (h.size i) hs.le hr (h.words i)
    (soft_le_envelope _ _ hs)

end BoundaryDomains.Controller
