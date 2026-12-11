import Theoretical.Hierarchy.Field.SumCheckModel
import Theoretical.Witness.WitnessProbability
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators Polynomial

namespace NPOracle

namespace SumCheck

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private theorem agreeing_points (g h : F[X]) (D : Nat)
    (hne : g ≠ h) (hg : g.natDegree ≤ D) (hh : h.natDegree ≤ D) :
    eventCount F (fun z => g.eval z = h.eval z) ≤ D := by
  classical
  have he : @Finset.filter F (fun z => g.eval z = h.eval z) (fun _ => Classical.propDecidable _)
      Finset.univ = (g - h).roots.toFinset := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset,
      Polynomial.mem_roots (sub_ne_zero.mpr hne), Polynomial.IsRoot.def,
      Polynomial.eval_sub, sub_eq_zero]
  unfold eventCount
  rw [he]
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans ((Polynomial.natDegree_sub_le _ _).trans (max_le hg hh)))

private def prependEquiv (r : Nat) : (Fin (r + 1) → F) ≃ F × (Fin r → F) where
  toFun tape := (tape 0, fun i => tape i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv tape := by funext i; induction i using Fin.cases <;> rfl
  right_inv _ := rfl

omit [Field F] [DecidableEq F] in
private theorem uniform_cons_expectation (r : Nat) (f : (Fin (r + 1) → F) → ℝ) :
    (∑ tape, uniformPrior _ tape * f tape) =
      ∑ z : F, uniformPrior F z * ∑ tail : Fin r → F, uniformPrior _ tail * f (Fin.cons z tail) := by
  let e := prependEquiv (F := F) r
  have hc := Fintype.card_congr e
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [uniformPrior, hc, Fintype.card_prod, Nat.cast_mul, mul_inv_rev, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro tail _
  change _ * f (Fin.cons z tail) = _
  ring

omit [Fintype F] in
theorem honest_sum_check (f : List F → F) (D total : Nat)
    (truthPoly : List F → Nat → F[X])
    (hdegree : ∀ h r, (truthPoly h r).natDegree ≤ D)
    (hpoly : ∀ h r z, (truthPoly h r).eval z = partialSum f (h ++ [z]) r)
    (history : List F) {rounds : Nat} (tape : Fin rounds → F)
    (hlen : history.length + rounds = total) :
    passes f (fun h => truthPoly h (total - (h.length + 1))) D history tape
      (partialSum f history rounds) = true := by
  induction rounds generalizing history with
  | zero => simp [passes, partialSum]
  | succ r ih =>
    have hr : total - (history.length + 1) = r := by omega
    have he (z : F) : (history ++ [z]).length + r = total := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    simp only [passes, hr, hdegree, hpoly, decide_true, Bool.true_and]
    have hs : partialSum f (history ++ [0]) r + partialSum f (history ++ [1]) r =
        partialSum f history (r + 1) := rfl
    simp only [hs, decide_true, Bool.true_and]
    exact ih _ _ (he _)

/-- The finite-field sum-check soundness bound for adaptive polynomial
messages chosen before the current challenge. -/
theorem adaptive_sum_check_sound (f : List F → F) (prover : List F → F[X])
    (D : Nat) (truthPoly : List F → Nat → F[X])
    (hdegree : ∀ h r, (truthPoly h r).natDegree ≤ D)
    (hpoly : ∀ h r z, (truthPoly h r).eval z = partialSum f (h ++ [z]) r)
    (history : List F) (rounds : Nat) (claim : F) (hwrong : claim ≠ partialSum f history rounds) :
    (∑ tape : Fin rounds → F, uniformPrior _ tape *
      ((indicator (passes f prover D history tape claim = true) 1 : Nat) : ℝ)) ≤
      (rounds : ℝ) * D / Fintype.card F := by
  classical
  induction rounds generalizing history claim with
  | zero =>
    have hz (tape : Fin 0 → F) : ¬ passes f prover D history tape claim = true := by
      simpa only [passes, decide_eq_true_eq, partialSum] using hwrong
    simp only [indicator_false (hz _), Nat.cast_zero, mul_zero, Finset.sum_const_zero, zero_mul, zero_div, le_refl]
  | succ r ih =>
    let g := prover history
    let h := truthPoly history r
    have hnonneg : 0 ≤ (r + 1 : ℝ) * D / Fintype.card F := by positivity
    by_cases hgate : g.natDegree ≤ D ∧ g.eval 0 + g.eval 1 = claim
    · have hne : g ≠ h := by
        intro he
        apply hwrong
        rw [← hgate.2, he, hpoly, hpoly, partialSum]
      have hroots := agreeing_points g h D hne hgate.1 (hdegree _ _)
      rw [uniform_cons_expectation r]
      have hstep (z : F) :
          (∑ tail : Fin r → F, uniformPrior _ tail *
            ((indicator (passes f prover D history (Fin.cons z tail) claim = true) 1 : Nat) : ℝ)) ≤
          ((indicator (g.eval z = h.eval z) 1 : Nat) : ℝ) + (r : ℝ) * D / Fintype.card F := by
        have hp (tail : Fin r → F) : passes f prover D history (Fin.cons z tail) claim =
            passes f prover D (history ++ [z]) tail (g.eval z) := by
          have hg₁ : (prover history).natDegree ≤ D := hgate.1
          have hg₂ : (prover history).eval 0 + (prover history).eval 1 = claim := hgate.2
          simp only [passes, Fin.cons_zero, Fin.cons_succ, hg₁, hg₂, decide_true, Bool.true_and, g]
        simp_rw [hp]
        by_cases hz : g.eval z = h.eval z
        · have hle : ∑ tail : Fin r → F, uniformPrior _ tail *
              ((indicator (passes f prover D (history ++ [z]) tail (g.eval z) = true) 1 : Nat) : ℝ) ≤ 1 := by
            calc
              _ ≤ ∑ tail : Fin r → F, uniformPrior _ tail := by
                apply Finset.sum_le_sum
                intro tail _
                have hI : ((indicator (passes f prover D (history ++ [z]) tail (g.eval z) = true) 1 : Nat) : ℝ) ≤ 1 := by
                  unfold indicator
                  split <;> norm_num
                simpa only [mul_one] using mul_le_mul_of_nonneg_left hI (uniformPrior_nonneg tail)
              _ = 1 := uniformPrior_total _
          rw [indicator_true hz, Nat.cast_one]
          linarith only [hle, show 0 ≤ (r : ℝ) * D / Fintype.card F by positivity]
        · have hw : g.eval z ≠ partialSum f (history ++ [z]) r := by
            simpa only [h, hpoly] using hz
          simpa only [indicator_false hz, Nat.cast_zero, zero_add] using
            ih (history ++ [z]) (g.eval z) hw
      apply (Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hstep z) (uniformPrior_nonneg z))).trans
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul _ _ ((r : ℝ) * D / _),
        uniformPrior_total F, one_mul]
      have he :
          (∑ z : F, uniformPrior F z * ((indicator (g.eval z = h.eval z) 1 : Nat) : ℝ)) ≤
            (D : ℝ) / Fintype.card F := by
        have hcast (z : F) : ((indicator (g.eval z = h.eval z) 1 : Nat) : ℝ) =
            @ite ℝ (g.eval z = h.eval z) (Classical.propDecidable _) 1 0 := by
          by_cases hz : g.eval z = h.eval z <;> simp [hz, indicator]
        simp_rw [hcast]
        rw [uniformPrior_event]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hroots) (Nat.cast_nonneg _)
      rw [Nat.cast_succ, add_mul, add_div, one_mul]
      linarith only [he]
    · have hz (tape : Fin (r + 1) → F) :
          ¬ passes f prover D history tape claim = true := by
        intro hp
        simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at hp
        exact hgate hp.1
      simp only [indicator_false (hz _), Nat.cast_zero, mul_zero, Finset.sum_const_zero]
      exact_mod_cast hnonneg

end SumCheck

end NPOracle
