import Paper.Foundations.Denominators.Simultaneous

/-! # The least common denominator at a fixed threshold -/

noncomputable section
namespace BoundaryDomains.GridCost

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r m n b N : ℕ} {A B : Block ℂ d r} {P Q : Square d}
variable {V : Type*} {E : V → V → Prop} {η z τ : ℝ}

variable [Fintype V]

theorem threshold_cost (hd : 0 < d) (hq : optimum .rational E d 0 < τ)
    (hr : τ ≤ optimum .real E d 0) (hz : 0 < z) (ht : z ≤ 1) :
    IsLeast (denominators E d z τ) (minimum E d z τ) ∧
      ⌈1/z⌉₊ ≤ minimum E d z τ ∧ minimum E d z τ ≤ budget (Fintype.card V) d z := by
  obtain ⟨T,hp,he⟩ := optimum_attained .real E d (le_refl 0)
  obtain ⟨b,hb,Q,hu,hc,hs,_⟩ := simultaneous_grid hd hz ht hp
  rw [zero_add] at hu
  have hh : b ∈ denominators E d z τ := ⟨Q,hu,hc,hr.trans_eq ((grid_score hs).trans he).symm⟩
  have hm : minimum E d z τ ∈ denominators E d z τ := Nat.sInf_mem ⟨b,hh⟩
  refine ⟨⟨hm, fun _ h => Nat.sInf_le h⟩,?_,(Nat.sInf_le hh).trans hb⟩
  obtain ⟨R,hR,hc',hh'⟩ := hm
  exact hc'.lower hR hz (hq.trans_le hh')

theorem least_bits (hd : 0 < d) (hq : optimum .rational E d 0 < τ)
    (hr : τ ≤ optimum .real E d 0) (hz : 0 < z) (ht : z ≤ 1) :
    IsLeast (bits '' denominators E d z τ) (bits (minimum E d z τ)) := by
  have hm := (threshold_cost hd hq hr hz ht).1
  refine ⟨Set.mem_image_of_mem _ hm.1,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact Nat.add_le_add_right (Nat.log_mono_right (hm.2 ha)) 1

end BoundaryDomains.GridCost
