import Statement.Inverse.CornerPayment.SlotCost
import Theoretical.Inverse.Payment.ChargeShift

/-! # Trimming a graph table inside its payment slot -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

variable {G : SimpleGraph (Fin n)} {e : Finset (Fin n × Fin n)}

theorem trim_table (hc : Closed D L) (he : Covers G e) {f : Fin n → R}
    (h : Cells P f) (hf : ∀ i, f i ∈ L) :
    ∃ g : Fin n → R, Packed G.Adj g ∧ (∀ i, P*g i=g i) ∧ (∀ i, g i ∈ L) ∧
      ∑ i, D.rk (f i) ≤ ∑ i, D.tr (g i) + defects D f + clashes D f e := by
  obtain ⟨g,hg,ht,hi,_,_,ha,hw⟩ := hc.trim h hf e
  refine ⟨g,⟨ht,?_⟩,hi,hg,hw⟩
  intro i j hij
  rcases he i j hij with h₁|h₁
  · exact ha _ h₁
  · exact rev (ht j) (ht i) (ha _ h₁)

theorem paid_le (D : Scale R) (P Z W : R) (n : ℕ) :
    D.rk (paid n P Z W) ≤ ∑ i : Fin n, D.rk (probe P Z W i.val) := by
  refine (D.rank_sum univ (fun i : Fin n =>
    Z^i.val * probe P Z W i.val * star (Z^i.val))).trans ?_
  exact sum_le_sum fun _ _ => (D.rank_right _ _).trans (D.rank_mul _ _)

theorem defects_pos [Fintype I] (D : Scale R) (f : I → R) : 0 ≤ defects D f :=
  sum_nonneg fun _ _ => D.rank_nonneg _

end BoundaryDomains.Payment
