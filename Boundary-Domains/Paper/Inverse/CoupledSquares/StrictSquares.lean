import Paper.Inverse.CoupledSquares.AllowedOrders
import Paper.Inverse.Assembly.FullDensity

/-! # Full orders and the least eventual defect period -/

noncomputable section
namespace BoundaryDomains.Coupled

open Matrix Finset Forms Reader Pauli
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}
variable {F : Coeff} {i j : Fin r} {q q' : Context r} {c e : Cell} {v : Label r}

theorem period (F : Coeff) (hr : 0 < r) (hz : 0 ≤ z)
    (ht : (r:ℝ)^2*z ≤ 1/1000000) :
    TailPeriod (deficit F (graph r).Adj z (quota r)) (4^r) ∧
      ∀ p, TailPeriod (deficit F (graph r).Adj z (quota r)) p → 4^r ∣ p := by
  obtain ⟨g,_,hp,hm,hg,_⟩ := exact_period (q := quota r) hz
    (fun _ hd => (allowed_orders F hr hd hz ht).1) ⟨_,model F r hz⟩
  have hu : g ∣ 4^r := (hg g).mp (dvd_refl _) _ (model F r hz)
  have hl : 4^r ∣ g := (hg _).mpr fun _ h => ((orders_iff F hr hz ht _).mp h).2
  rw [← Nat.dvd_antisymm hu hl]
  exact ⟨hp,hm⟩

theorem coupled_squares (hr : 0 < r) :
    Fintype.card (Node r) = 4*(6*r + 16*Nat.choose r 2) ∧
    ∀ F : Coeff, strict F (graph r).Adj = quota r ∧ soft F (graph r).Adj = quota r ∧
      (∀ d, Reaches F (graph r).Adj 0 (quota r) d ↔ 0 < d ∧ 4^r ∣ d) ∧
      TailPeriod (deficit F (graph r).Adj 0 (quota r)) (4^r) ∧
      ∀ p, TailPeriod (deficit F (graph r).Adj 0 (quota r)) p → 4^r ∣ p := by
  have ht : (r:ℝ)^2*0 ≤ 1/1000000 := by norm_num
  exact ⟨count_vertices r,fun F => ⟨(endpoints F r).1,(endpoints F r).2,
    orders_iff F hr le_rfl ht,period F hr le_rfl ht⟩⟩

end BoundaryDomains.Coupled
