import Statement.Inverse.Printer.TempData
import Statement.Inverse.CornerPayment.SlotCost
import Statement.Foundations.Oracle.OracleGraph

/-! # Commands for a graph in the order given by its vertex numbering -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

open Payment
variable {f : ℕ → Mark} {T : ℕ → ℕ} {l m j i : ℕ} {g : Core → R}
  {e : Finset (Fin n × Fin n)} {G : SimpleGraph (Fin n)}

def arcs (G : SimpleGraph (Fin n)) := univ.filter (fun a : Fin n × Fin n => G.Adj a.1 a.2)

def graphRows (e : Finset (Fin n × Fin n)) : Request → Prop
  | .shift j => j ∈ (range n).erase 0
  | .square i => i < n
  | .edge i j => ∃ a ∈ e, a.1.val=i ∧ a.2.val=j
  | _ => False

structure GraphPrint (f : ℕ → Mark) (T : ℕ → ℕ) (L : ℕ → Effective.Graph) : Prop where
  dates : Printed f T
  size : ∀ i, 0 < (L i).n
  words : ∀ i, Spelling f (start T i) (duration T i) (L i).n (graphRows (arcs (L i).G))

def density (F : Coeff) (L : ℕ → Effective.Graph) (i : ℕ) :=
  strict F (L i).G.Adj / (L i).n

def capacity (L : ℕ → Effective.Graph) (i : ℕ) :=
  soft .complex (L i).G.Adj / (L i).n

end BoundaryDomains.Controller
