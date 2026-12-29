import Theoretical.Inverse.DiagramInput.GraphTests
import Paper.Inverse.FiniteTrace.SourceFactor
import Theoretical.Inverse.TraceMetric.TracePair
import Paper.Inverse.CornerPayment.LimitingPenalty
import Theoretical.Inverse.Printer.SensorScalar

/-! # Soundness of the same graph tape in a tracial product -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Payment
variable {f : ℕ → Mark} {T : ℕ → ℕ} {l m j i : ℕ} {g : Core → Square d}
  {e : Finset (Fin n × Fin n)} {G : SimpleGraph (Fin n)} {P Z W : Square d} {L : ℕ → Effective.Graph}

theorem GraphPrint.product (h : GraphPrint f T L) {w : Ultrafilter ℕ}
    (hw : (w : Filter ℕ) ≤ atTop) {D : Scale (Tracial.Product w)}
    (ht : ∀ A, D.tr A=(Tracial.tau w A).re) :
    Reads D ⊤ (convert true f) T (capacity L) := by
  let _ : StarModule ℂ (Tracial.Product w) := ⟨(Tracial.fixed_factor w hw).star_scale⟩
  intro i g hg y hy hs
  apply graph_reader (h.words i) (printed_size h i) hy hs
  obtain ⟨hl,hr⟩ := Unitary.mem_iff.mp (hg.units false)
  have hz : Between 1 1 (g keyZ) := ⟨hl,hr,mul_one _,one_mul _⟩
  have hv := product_corner (arcs_cover (L i).G) (h.size i) hw ht (IsStarProjection.one _) hz
    hg.proj (one_mul _) (lens_fixed (g keyV))
  rw [D.unit,mul_one] at hv
  exact hv

end BoundaryDomains.Controller
