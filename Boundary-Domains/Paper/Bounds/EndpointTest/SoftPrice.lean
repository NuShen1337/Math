import Theoretical.Bounds.EndpointTest.KernelEstimate
import Paper.Bounds.CongruenceSeries.LocalLimit
import Paper.Bounds.ColumnPlacement.SoftFill
import Paper.Inverse.Limits.TraceNorm
import Theoretical.Foundations.Coefficients.Realification
import Theoretical.Foundations.Tables.Endpoints

/-! # The trace cost of an almost optimal real packing -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem fill_energy (hs : 0 < s) (k : ℕ) (T : Finset (Fin s))
    (hr : 1 - ((mask T).rank : ℝ)/s ≤ y)
    (hm : 0 ≤ M-k • (1-mask T)) (hx : 0 ≤ x)
    (he : M-k • (1-mask T) ≤ x • (1 : Square s)) :
    hsSquare M ≤ 2*x^2 + 2*((k : ℝ)^2*y) := by
  have h := hs_sum_le (M-k • (1-mask T)) (k • (1-mask T))
  rw [sub_add_cancel,hs_copies,hs_projection (Residual.complement (mask_proj T)),missing_rank hs] at h
  have ho := hs_op hs (order_norm hm hx he)
  exact h.trans (add_le_add (by gcongr) (by gcongr))

theorem soft_mass_bound [Fintype V] (h : Setup G b k n t) (hb : 0 < b)
    (hk : 0 < k) (hp : p.Prime) (ha : (k : ℝ)/b ≤ soft .complex G)
    (hc : ∀ d (P : Square d), Measured F G b k n t p P → y ≤ mass P)
    (hx : 0 < x) :
    y ≤ (2*((Fintype.card (Edge G) : ℝ)*b^2*k^2*x^2)^2 + 2*((k : ℝ)^2*(x/((k : ℝ)/b)))) /
      ((t+2 : ℝ)*k^2) := by
  obtain ⟨d,hd⟩ := soft_ge_iff.mp ha x hx x hx
  obtain ⟨hd',P,hp',hu⟩ := hd.realify
  obtain ⟨s,T,Z,hs,_,hr,hz,hm,he⟩ := soft_fill hp' hd' hb hk
  apply (transfer_mass h hp hk hs hc hz).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine fill_energy hs k T ?_ hm (by positivity) he
  rw [hr,sub_le_iff_le_add,← sub_le_iff_le_add']
  have hh : 0 < (k : ℝ)/b := by positivity
  refine le_min (sub_le_self _ (by positivity)) ?_
  rw [le_div_iff₀ hh,sub_mul,one_mul,div_mul_cancel₀ _ hh.ne']
  exact hu

end BoundaryDomains.Bounds.Capacity
