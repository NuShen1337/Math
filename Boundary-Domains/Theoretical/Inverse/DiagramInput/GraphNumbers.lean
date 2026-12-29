import Statement.Inverse.DiagramInput.GraphJob
import Theoretical.Inverse.CornerPayment.ChargeBound

/-! # The normalized graph readings lie in the allowed interval -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Payment
variable {f : ℕ → Mark} {T : ℕ → ℕ} {l m j i : ℕ} {g : Core → Square d}
  {e : Finset (Fin n × Fin n)} {G : SimpleGraph (Fin n)} {P Z W : Square d} {L : ℕ → Effective.Graph}

theorem GraphPrint.strict_unit (h : GraphPrint f T L) (F : Coeff) : UnitStream (density F L) := by
  intro i
  obtain ⟨ha,hb,hc⟩ := graph_range (L i).G F
  have hn := h.size i
  exact ⟨div_nonneg ha (by positivity),(div_le_one (by positivity)).mpr (hb.trans hc)⟩

theorem GraphPrint.soft_unit (h : GraphPrint f T L) : UnitStream (capacity L) := by
  intro i
  obtain ⟨ha,hb,hc⟩ := graph_range (L i).G .complex
  have hn := h.size i
  exact ⟨div_nonneg (ha.trans hb) (by positivity),(div_le_one (by positivity)).mpr hc⟩

end BoundaryDomains.Controller
