import Theoretical.Hierarchy.Advice.GapMajority
import Paper.BaselineModel

namespace NPOracle.Baseline

variable {Ω W : Type} {n : Nat}

def accepts (R : Ω → W → Prop) (a : ℝ) (sample : Fin n → Ω) : Prop :=
  ∃ (pick : Fin n → Bool) (proof : Fin n → W),
    (∀ i, pick i = true → R (sample i) (proof i)) ∧
    a * n ≤ ((Finset.univ.filter (fun i => pick i = true)).card : ℝ)

theorem accepts_iff [Nonempty W] (R : Ω → W → Prop) (a : ℝ) (sample : Fin n → Ω) :
    accepts R a sample ↔ a * n ≤ (eventCount (Fin n) (fun i => ∃ w, R (sample i) w) : ℝ) := by
  classical
  unfold eventCount
  constructor
  · rintro ⟨pick,proof,valid,enough⟩
    refine enough.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,proof i,valid i (Finset.mem_filter.mp hi).2⟩
  · intro enough
    let P := fun i => ∃ w, R (sample i) w
    refine ⟨fun i => decide (P i), fun i => if h : P i then Classical.choose h else Classical.arbitrary W,
      fun i hi => ?_,?_⟩
    · have h := of_decide_eq_true hi
      simp only [dite_eq_left h]
      exact Classical.choose_spec h
    · simpa only [decide_eq_true_eq,P] using enough

variable [Fintype Ω]

private theorem count_sum (P : Ω → Prop) [DecidablePred P] :
    (eventCount Ω P : ℝ) = ∑ z, if P z then (1 : ℝ) else 0 := by
  classical
  unfold eventCount
  rw [← Finset.sum_filter]
  simp
  congr 1
  ext
  simp

private theorem moment (g : Ω → ℝ) (mean : ∑ z, g z = 0) (bound : ∀ z, g z ^ 2 ≤ 1)
    (n : Nat) :
    (∑ x : Fin n → Ω, (∑ i, g (x i))^2) ≤ n * (Fintype.card Ω : ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step (x : Fin n → Ω) :
        (∑ z, (g z + ∑ i, g (x i))^2) =
          (∑ z, g z ^ 2) + (Fintype.card Ω : ℝ) * (∑ i, g (x i))^2 := by
      simp only [add_sq,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,mean]
      simp
    have small : ∑ z, g z ^ 2 ≤ (Fintype.card Ω : ℝ) :=
      (Finset.sum_le_sum (s := Finset.univ) (fun z _ => bound z)).trans (by simp)
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Ω)), Fintype.sum_prod_type,
      Finset.sum_comm]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
      step,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_succ]
    refine (add_le_add (mul_le_mul_of_nonneg_left small (by positivity))
      (mul_le_mul_of_nonneg_left ih (by positivity))).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

variable [Nonempty Ω] [Nonempty W]

omit [Nonempty W] in
private theorem tail (R : Ω → W → Prop) (k : Nat) (pos : 0 < k)
    (bad : (Fin (3*k^2) → Ω) → Prop)
    (far : ∀ x, bad x → 3 * (k : ℝ) ≤
      |(eventCount (Fin (3*k^2)) (fun i => ∃ w, R (x i) w) : ℝ) - (3*k^2 : Nat) * rate R|) :
    3 * eventCount _ bad ≤ Fintype.card (Fin (3*k^2) → Ω) := by
  classical
  let n := 3*k^2
  let P := fun z => ∃ w, R z w
  let g := fun z => (if P z then (1 : ℝ) else 0) - rate R
  have N : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have avg : ∑ z, g z = 0 := by
    simp only [g,Finset.sum_sub_distrib,← count_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold rate P
    rw [mul_div_cancel₀ _ N.ne',sub_self]
  have small : ∀ z, g z ^ 2 ≤ 1 := by
    have lo : 0 ≤ rate R := by unfold rate; positivity
    have hi : rate R ≤ 1 := by
      apply (div_le_one N).mpr
      exact Nat.cast_le.mpr (Finset.card_le_univ _)
    intro z
    unfold g
    split <;> nlinarith
  have each (x : Fin n → Ω) :
      (if bad x then (1 : ℝ) else 0) * (3 * (k : ℝ))^2 ≤ (∑ i, g (x i))^2 := by
    split
    · rename_i h
      rw [one_mul,← sq_abs (∑ i, g (x i))]
      apply pow_le_pow_left₀ (by positivity)
      simp only [g,Finset.sum_sub_distrib,← count_sum,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      exact far x h
    · rw [zero_mul]; positivity
  have total := (Finset.sum_le_sum (s := Finset.univ) (fun x _ => each x)).trans (moment g avg small n)
  rw [← Finset.sum_mul,← count_sum] at total
  have goal : 3 * (eventCount _ bad : ℝ) ≤ (Fintype.card Ω : ℝ)^n := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by unfold n; positivity)
    rw [mul_left_comm]
    convert total using 1
    unfold n
    push_cast
    ring
  rw [Fintype.card_fun,Fintype.card_fin]
  exact_mod_cast goal

/-- A single threshold works in both directions. Arthur samples 3 k²
independent inputs. Merlin marks the samples to certify for the requested bit. -/
theorem two_sided (R : Bool → Ω → W → Prop) (truth : Bool) (a : ℝ)
    (k : Nat) (pos : 0 < k)
    (high : a + 1 / (k : ℝ) ≤ rate (R truth))
    (low : rate (R (!truth)) ≤ a - 1 / (k : ℝ)) :
    3 * eventCount (Fin (3*k^2) → Ω) (fun x => ¬accepts (R truth) a x) ≤
        Fintype.card (Fin (3*k^2) → Ω) ∧
    3 * eventCount (Fin (3*k^2) → Ω) (accepts (R (!truth)) a) ≤
        Fintype.card (Fin (3*k^2) → Ω) := by
  let n := 3*k^2
  have nn : (0 : ℝ) ≤ n := by positivity
  have gap : (n : ℝ) * (1 / (k : ℝ)) = 3 * (k : ℝ) := by
    have hk : (0 : ℝ) < k := by exact_mod_cast pos
    unfold n
    push_cast
    rw [← mul_div_assoc,mul_one,div_eq_iff hk.ne']
    ring
  constructor
  · apply tail (R truth) k pos
    intro x h
    rw [accepts_iff,not_le] at h
    apply le_trans _ (neg_le_abs _)
    have scaled := mul_le_mul_of_nonneg_left high nn
    rw [mul_add,gap] at scaled
    linarith only [scaled,h]
  · apply tail (R (!truth)) k pos
    intro x h
    rw [accepts_iff] at h
    apply le_trans _ (le_abs_self _)
    have scaled := mul_le_mul_of_nonneg_left low nn
    rw [mul_sub,gap] at scaled
    linarith only [scaled,h]

end NPOracle.Baseline
