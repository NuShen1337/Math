import Theoretical.Inverse.DiagramInput.GraphTests
import Theoretical.Inverse.Printer.KeptCount
import Paper.Inverse.CornerPayment.StrictPenalty
import Theoretical.Inverse.Printer.SensorScalar

/-! # Soundness of the graph tape in a finite matrix algebra -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Payment
variable {f : ℕ → Mark} {T : ℕ → ℕ} {l m j i : ℕ} {g : Core → Square d}
  {e : Finset (Fin n × Fin n)} {G : SimpleGraph (Fin n)} {P Z W : Square d} {L : ℕ → Effective.Graph}

theorem GraphPrint.finite (h : GraphPrint f T L) (ht : D.tr=matrixTr d)
    {S : Subring (Square d)} (he : ∀ X, X ∈ S ↔ Entries F X) :
    Reads D S (convert true f) T (density F L) := by
  intro i g hg y hy hs
  apply graph_reader (h.words i) (printed_size h i) hy hs
  have hz := (Unitary.mem_iff.mp (hg.units false)).1
  have ha := InBox.of_unit (hg.units true) ((he _).mp (hg.inside _))
  have hv := strict_payment (arcs_cover (L i).G) (h.size i) ht (IsStarProjection.one _) hz
    ((one_mul _).trans (mul_one _).symm) hg.proj (one_mul _) (lens_fixed (g keyV))
    ((he _).mp (hg.inside _)) ((he _).mp (hg.inside _)) ha.lens.field
  rw [D.unit,mul_one] at hv
  exact hv

end BoundaryDomains.Controller
