import Theoretical.Inverse.Switchboard.ExceptionalRank

/-! # The unique charged clock block has rank eight and norm equal to the last decrement -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p q : ℕ}

theorem Trajectory.exact_error (a : Trajectory p q) (hq : 0 < q) (hp : q ≤ p) (N : ℕ) :
    let E := display (fun i => a.values N (low i) - a.nextValues N i)
    E.rank = 8 ∧ ‖E‖ = a.error N := by
  let n := 2^N
  let v : Fin n → ℚ := fun i => a.values N (low i) - a.nextValues N i
  have hp₀ : 0 < a.error N := (a.decrease hq hp N).1
  let j : Fin n := ⟨0,by unfold n; positivity⟩
  have hv : (v j : ℝ) = a.error N := by
    unfold v
    rw [Rat.cast_sub,a.low_error,ite_eq_left (show j.val = 0 from rfl)]
  have hv' : (v j : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_ratCast,hv]
    exact_mod_cast hp₀.ne'
  let E := sitesEquiv n
  let f : PairSite → {i : Fin (8*n) // (v (E.symm i).2 : ℂ) ≠ 0} :=
    fun x => ⟨E (x,j),by simpa using hv'⟩
  have hf : Function.Injective f := by
    intro x y h
    exact congrArg Prod.fst (E.injective (congrArg Subtype.val h))
  obtain ⟨hr,hu⟩ := a.exceptional hq hp N
  change (display v).rank = 8 ∧ ‖display v‖ = _
  refine ⟨le_antisymm hr ?_,le_antisymm hu ?_⟩
  · rw [display_diagonal,rank_diagonal]
    simpa [PairSite,E] using Fintype.card_le_of_injective _ hf
  rw [display_diagonal,l2_opNorm_diagonal]
  have h := norm_le_pi_norm (fun i => (v (E.symm i).2 : ℂ)) (E (.inl 0,j))
  rw [E.symm_apply_apply,← Complex.ofReal_ratCast,hv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp₀] at h
  exact h

theorem Trajectory.eight_sites (a : Trajectory p q) (i : Fin (2^3)) :
    let k := if i.val < 2 then 3 else if i.val < 4 then 2 else 1
    a.values 3 (low i) = a.ρ k ∧
      a.nextValues 3 i = a.ρ (if i.val = 0 then 4 else k) ∧ a.values 3 (high i) = 1 := by
  have he : ∀ j : Fin (2^3),
      let k := if j.val < 2 then 3 else if j.val < 4 then 2 else 1
      level 3 ((low j).val+1) = k ∧ level 3 (j.val+1)+1 = if j.val = 0 then 4 else k := by decide
  exact ⟨congrArg a.ρ (he i).1,congrArg a.ρ (he i).2,a.high_value i⟩

end BoundaryDomains.Clock
