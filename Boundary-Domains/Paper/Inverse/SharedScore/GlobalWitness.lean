import Theoretical.Inverse.SharedScore.GlobalCount
import Paper.Inverse.GraphScore.SharpPrice
import Theoretical.Inverse.GraphScore.SimpleEdges

/-! # Realizing the singular directions with a single copy of each control clique -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable [Fintype J] [Fintype V]

variable (L : J → Row V) {Y : Table V m}

omit [Fintype V] in
theorem global_irrefl (L : J → Row V) (x) : ¬ globalEdge L x x := by
  change ¬sharpEdge L (globalName L x) (globalName L x)
  cases globalName L x with
  | inl a => exact (setup L).no_loop a
  | inr _ => exact id

theorem global_simple :
    ∃ H : SimpleGraph (GlobalGraph L), ∀ (F : Coeff) (d : ℕ) (z : ℝ),
      optimum F H.Adj d z = optimum F (globalEdge L) d z := by
  exact ⟨_,fun F d z => undirected_optimum F (globalEdge L) (global_irrefl L) d z⟩

theorem global_realize (hy : Program.Feasible F Y) (hz : 0 ≤ z) :
    ∃ P : Table (GlobalGraph L) (11*m), Fits .complex (globalEdge L) z P ∧
      totalRank P + 11 * shortCount L Y z = globalQuota L * (11*m) := by
  let U : V → Forms.Frame m := fun v => ⟨Y v,(hy v).1⟩
  obtain ⟨P,X,hp,hf,h⟩ := graph_witness L U hz
  have ht := sharp_fits L P X hp (fun j => (h j).2.1)
    (fun j => (h j).2.2.1) (fun j => (h j).2.2.2.1) hz
  exact ⟨_,copy_fits ht (globalName L),
    global_full L (P := P) (X := X) (fun j => badCount ((L j).value Y) z)
      (fun j => (h j).2.2.2.2) hf⟩

theorem global_bound (hy : Program.Feasible F Y) (hm : 0 < m) (hz : 0 ≤ z) :
    (globalQuota L : ℝ) - optimum .complex (globalEdge L) (11*m) z ≤
      (shortCount L Y z : ℝ) / m := by
  obtain ⟨P,hp,hr⟩ := global_realize L hy hz
  apply le_trans (sub_le_sub_left hp.le_optimum _)
  have he : (totalRank P : ℝ) + 11 * (shortCount L Y z : ℝ) = (globalQuota L : ℝ)*(11*m) := by
    exact_mod_cast hr
  rw [score,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith

end BoundaryDomains.Compiler
