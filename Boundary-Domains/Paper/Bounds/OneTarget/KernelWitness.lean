import Theoretical.Bounds.EdgeValue.EigenMass
import Paper.Bounds.EdgeValue.DiminishingCost

/-! # A zero-trace configuration supplies a finite strict witness -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V : Type} [Fintype V] {G : V → V → Prop} {F : Coeff}
  {b k n t p d : ℕ} {u v x : ℝ}


theorem zero_cost_witness (hs : Setup G b k n t) (hb : 0 < b) (hk : 0 < k)
    {P : Square d} (ha : Measured F G b k n t p P) (hc : mass P ≤ 0) :
    ∃ s, 0 < s ∧ ∃ R : Table V s, Fits F G 0 R ∧ (k:ℝ)/b ≤ score R := by
  obtain ⟨s,Z,hd,_,hz,hr,_⟩ := decode_compression hs hk ha
  have hp : (defect G Z).rank = 0 := by
    by_contra hn
    have hm : 0 < rankValue P := by
      rw [hr,rankValue]
      exact div_pos (div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) (by positivity))
        (by positivity)
    exact hc.not_gt (positive_mass (measured_positive ha) hm)
  obtain ⟨L,hL,hf,h,he⟩ := kernel_projector (field_defect (G := G) hz)
  obtain ⟨R,hR,hc'⟩ := strict_rows hz hL hf h
  refine ⟨s,hd,R,hR,?_⟩
  have hq := score_from_count hb hd hc'
  rwa [he,hp,Nat.sub_zero,div_self (by positivity),mul_one] at hq

theorem trace_pos_of_missing (hs : Setup G b k n t) (hb : 0 < b) (hk : 0 < k)
    (h : ∀ s, 0 < s → optimum F G s 0 < (k:ℝ)/b)
    {P : Square d} (ha : Measured F G b k n t p P) : 0 < mass P := by
  by_contra! hc
  obtain ⟨s,hd,_,hR,hv⟩ := zero_cost_witness hs hb hk ha hc
  exact (h s hd).not_ge (hv.trans hR.le_optimum)

end BoundaryDomains.Bounds.Capacity
