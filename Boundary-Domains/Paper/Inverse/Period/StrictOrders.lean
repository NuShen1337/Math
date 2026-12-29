import Paper.Inverse.Period.AxisSimilarity
import Paper.Inverse.Period.Saturation

/-! # The exact set of attaining orders when the program costs one -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable [Fintype J] [Fintype V]

open Factor Program

theorem global_order_law (hF : F = .rational ∨ F = .gaussian)
    (f : J → Expr V) (h : ∀ j, ∀ {n : ℕ} (X : Table V n), (L j).value X = eval X (f j))
    (hu : ∀ n, 0 < n → price F f n 0 = 1) (H : SimpleGraph (GlobalGraph L))
    (he : ∀ d, optimum F H.Adj d 0 = optimum F (globalEdge L) d 0) :
    strict F H.Adj = (globalQuota L:ℝ)-1 ∧
    ∀ d, 0 < d → (optimum F H.Adj d 0 = (globalQuota L:ℝ)-1 ↔ 11*copies F ∣ d) := by
  have hk := copies_pos F
  have cap (n : ℕ) (hn : 0 < n) : optimum F H.Adj n 0 ≤ (globalQuota L:ℝ)-1 := by
    have hr := global_field_read (F := F) (L := L) f (fun j => h j) hn
    rw [hu _ (Nat.mul_pos hn hk),← he,le_sub_comm] at hr
    exact (optimum_multiple F H.Adj (le_refl 0) hn (by positivity : 0 < 11*n)
      (dvd_mul_left _ _)).trans hr
  have hit : (globalQuota L:ℝ)-1 ≤ optimum F H.Adj (11*copies F) 0 := by
    have hv := global_field_write (F := F) L f (fun j => h j) one_pos
    rw [hu _ one_pos,one_mul,← he] at hv
    exact sub_le_comm.mp hv
  refine ⟨(envelope_le (le_refl 0) fun n hn _ hp => hp.le_optimum.trans (cap n hn)).antisymm
    (hit.trans (optimum_le_envelope F H.Adj (by positivity) le_rfl)),fun n hn => ⟨?_,?_⟩⟩
  · intro ha
    obtain ⟨T,X,hp,hs⟩ := global_optimum F L n (le_refl 0)
    rw [← he,ha] at hs
    exact full_order hF (sharp_control hp) (exact_control f h hu hp hn hs.ge)
  · intro hv
    exact (cap n hn).antisymm
      (hit.trans (optimum_multiple F H.Adj (le_refl 0) (by positivity) hn hv))

end BoundaryDomains.Compiler
