import Paper.Bounds.FlowLimits.OrderExchange
import Paper.Foundations.GroupGraphs.UnitExample

/-! # A connected graph with a one-unit discrepancy between the two limits -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

open Filter Topology

theorem fixed_window_readings [Nonempty V] (hL : ∀ v, ¬E v v)
    (hs : ∀ u v, E u v → E v u) (hz : 0 < z)
    (h : envelope .complex E z = soft .complex E) (ht : 0 < T) :
    soft .complex E ≤ best E T ∧
      best E T ≤ soft .complex E + Real.log (1+1/z)/T :=
  ⟨soft_le_best hL hs ht.le,(best_upper hL ht hz).trans_eq (by rw [h])⟩

theorem unit_dynamics :
    ∃ (B : ℕ) (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      3 ≤ B ∧ G.Connected ∧ Fintype.card W = 12*B-1 ∧
      terminal G.Adj = (B:ℝ)-1 ∧
      (∀ T : ℝ, 0 < T → (B:ℝ) ≤ best G.Adj T ∧
        best G.Adj T ≤ (B:ℝ) + Real.log (1+2^28)/T) ∧
      Tendsto (best G.Adj) atTop (𝓝 (B:ℝ)) ∧
      Tendsto (fun T => best G.Adj T - terminal G.Adj) atTop (𝓝 (1:ℝ)) := by
  obtain ⟨B,W,hW,G,hb,hc,hn,h⟩ := RootTable.unit_example
  let : Nonempty W := hc.nonempty
  obtain ⟨_,hw,hA,ha,hg,_⟩ := h .complex
  have hL : ∀ v, ¬ G.Adj v v := fun v => G.loopless.irrefl v
  have hs : ∀ u v, G.Adj u v → G.Adj v u := fun _ _ h => h.symm
  obtain ⟨_,_,hl,he,hd⟩ := dynamical_gap hL hs
  rw [hg] at hd
  rw [ha] at hl
  refine ⟨B,W,hW,G,hb,hc,hn,he.trans hA,?_,hl,hd⟩
  intro T ht
  have hz : (0:ℝ) < 1/2^28 := by positivity
  have hv : envelope .complex G.Adj (1/2^28) = soft .complex G.Adj :=
    (hw _ hz le_rfl).csSup_eq.trans ha.symm
  simpa only [ha,one_div,inv_inv] using fixed_window_readings hL hs hz hv ht

end BoundaryDomains.Bounds.Flow
