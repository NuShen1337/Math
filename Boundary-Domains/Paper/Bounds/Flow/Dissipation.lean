import Paper.Bounds.Flow.GlobalPath
import Theoretical.Bounds.Flow.TraceCalculus
import Theoretical.Bounds.Flow.FlowTrace

/-! # Global solutions, pointwise trace bounds and the dissipation identity -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {t : ℝ}

theorem dissipates (hq : IsPath P Q) (ht : 0 ≤ t) (hp : ∀ i, IsProjection (Q t i)) :
    HasDerivAt (fun s => value P (Q s)) ((-2 / (totalRank P:ℝ)) * dissipation (Q t)) t := by
  have hd := value_deriv (hq.2 t ht) hp P
  rw [summed_drop hp] at hd
  convert hd using 1
  ring

theorem flow_exists (hp : ∀ i, IsProjection (P i)) (hd : 0 < d)
    (hr : 0 < totalRank P) :
    ∃ Q : ℝ → Table V d, Q 0 = P ∧ ∀ t ≥ 0,
      HasDerivAt Q (velocity (Q t)) t ∧
      (∀ i, IsProjection (Q t i) ∧ (Q t i).rank = (P i).rank) ∧
      HasDerivAt (fun s => value P (Q s))
        ((-2 / (totalRank P:ℝ)) * ∑ i, energy ((1-Q t i)*mass (Q t)*Q t i)) t ∧
      score P ≤ value P (Q t) ∧ value P (Q t) ≤ Fintype.card V := by
  obtain ⟨Q,hq,he⟩ := global_path hp
  refine ⟨Q,hq.1,fun t ht => ?_⟩
  have hh := fun i => (he t ht i).1
  exact ⟨hq.2 t ht,he t ht,dissipates hq ht hh,
    rank_bounds hd hr hh (fun i => (he t ht i).2)⟩

end BoundaryDomains.Bounds.Flow
