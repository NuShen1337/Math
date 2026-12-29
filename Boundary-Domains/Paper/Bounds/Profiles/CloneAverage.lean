import Theoretical.Bounds.Weights.UniformChoice
import Paper.Bounds.Profiles.TwoLosses

/-! # Averaging the score, the rank price and the trace error over representatives -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Filter Topology Matrix Plateau
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {E : V → V → Prop}
  {d n k l : ℕ} {z t s b : ℝ} {P : Table V d} {Q : Table V n}

theorem edge_sum (E : V → V → Prop) (g : V → V → ℝ) :
    ∑ e ∈ edges E, g e.1 e.2 = ∑ u, ∑ v, if E u v then g u v else 0 := by
  rw [edges,Finset.sum_filter,Fintype.sum_prod_type]

theorem edges_copies (E : V → V → Prop) (g : V × Fin k → V × Fin k → ℝ) :
    ∑ e ∈ edges (copiesOf E k), g e.1 e.2 =
      ∑ e ∈ edges E, ∑ i, ∑ j, g (e.1,i) (e.2,j) := by
  rw [edge_sum,edge_sum E (fun u v => ∑ i, ∑ j, g (u,i) (v,j)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Fintype.sum_prod_type,copiesOf]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : E u v <;> simp [h]

theorem choices_edges [NeZero k] (he : ∀ v, ¬E v v)
    (g : V × Fin k → V × Fin k → ℝ) :
    (k:ℝ)^2 * ∑ f : V → Fin k, ∑ e ∈ edges E, g (e.1,f e.1) (e.2,f e.2) =
    (Fintype.card (V → Fin k):ℝ) * ∑ e ∈ edges (copiesOf E k), g e.1 e.2 := by
  rw [edges_copies,Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨u,v⟩ hv
  have h : u ≠ v := by
    rintro rfl
    exact he u (mem_edges.mp hv)
  exact joint_marginal h (fun i j => g (u,i) (v,j))

theorem score_copies (P : Table V d) (k : ℕ) :
    score (fun v : V × Fin k => P v.1) = (k:ℝ)*score P := by
  simp only [score,totalRank,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,← Finset.mul_sum,Nat.cast_mul,mul_div_assoc]

theorem duplicate_profile (E : V → V → Prop) (k : ℕ) (P : Table V d) :
    sample (copiesOf E k) (fun v : V × Fin k => P v.1) = dilation k (sample E P) := by
  refine Prod.ext (Prod.ext (score_copies P k) ?_) ?_
  · change price (copiesOf E k) (fun v => P v.1) = (k:ℝ)^2 * price E P
    have hh := edges_copies E
      (fun v w : V × Fin k => ((P v.1 * P w.1).rank:ℝ)/d)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← Finset.mul_sum] at hh
    rw [sq,mul_assoc]
    exact hh
  · change traceError (copiesOf E k) (fun v => P v.1) = (k:ℝ)^2 * traceError E P
    rw [← total_error,← total_error]
    have hh := edges_copies E
      (fun v w : V × Fin k => (P v.1 * P w.1).trace.re / d)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← Finset.mul_sum] at hh
    rw [sq,mul_assoc]
    exact hh

theorem choices_score [NeZero k] (Y : Table (V × Fin k) d) :
    (k:ℝ) * ∑ f : V → Fin k, score (fun v => Y (v,f v)) =
      (Fintype.card (V → Fin k):ℝ) * score Y := by
  simp only [score,totalRank,Nat.cast_sum,Finset.sum_div]
  rw [Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => marginal v (fun i => ((Y (v,i)).rank:ℝ)/d)

end BoundaryDomains.Bounds.Loss
