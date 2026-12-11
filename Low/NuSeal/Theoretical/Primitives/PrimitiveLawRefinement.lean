import Theoretical.Probability.FiniteVariation
import Theoretical.Transfer.Negligible

/-! # Quantitative transport from reference laws to implemented laws

Bounds apply to arbitrary real-probability tests. Thus they apply to a finite
quantum computation on a classical challenge without assuming that classical
computational security implies quantum computational security.
-/
namespace NuSeal.PrimitiveLawRefinement
open FiniteRealLaw
open scoped BigOperators

theorem totalVariation_bool (mu nu : FiniteRealLaw Bool) :
    totalVariation mu nu = |mu.weight true - nu.weight true| := by
  have hm := mu.total
  have hn := nu.total
  simp only [Fintype.sum_bool] at hm hn
  have hd : mu.weight false - nu.weight false = -(mu.weight true - nu.weight true) := by
    linarith
  simp only [totalVariation, Fintype.sum_bool, hd, abs_neg]
  ring

theorem kernel_gap_le_tv {A : Type*} [Fintype A]
    (mu nu : FiniteRealLaw A) (test : Test A) :
    |mu.kernelAcceptance test - nu.kernelAcceptance test| ≤ totalVariation mu nu := by
  have ht := totalVariation_bind_le mu nu test
  rw [totalVariation_bool] at ht
  simpa [kernelAcceptance, testAcceptance, prob, expect, indicator, Fintype.sum_bool] using ht

theorem gap_refinement {A : Type*} [Fintype A]
    (actual0 actual1 ideal0 ideal1 : FiniteRealLaw A) (test : Test A)
    (e0 e1 : ℝ) (h0 : totalVariation actual0 ideal0 ≤ e0)
    (h1 : totalVariation actual1 ideal1 ≤ e1) :
    |actual0.kernelAcceptance test - actual1.kernelAcceptance test| ≤
      |ideal0.kernelAcceptance test - ideal1.kernelAcceptance test| + e0 + e1 := by
  have ha := (kernel_gap_le_tv actual0 ideal0 test).trans h0
  have hb := (kernel_gap_le_tv actual1 ideal1 test).trans h1
  have h := abs_sub_le (actual0.kernelAcceptance test) (ideal0.kernelAcceptance test)
    (actual1.kernelAcceptance test)
  have h' := abs_sub_le (ideal0.kernelAcceptance test) (ideal1.kernelAcceptance test)
    (actual1.kernelAcceptance test)
  rw [abs_sub_comm (ideal1.kernelAcceptance test) (actual1.kernelAcceptance test)] at h'
  linarith

theorem negligible_abs {f : Nat → ℝ} (hf : Negligible f) :
    Negligible (fun n => |f n|) := by
  intro k
  obtain ⟨N, hN⟩ := hf k
  exact ⟨N, fun n hn => by simpa only [abs_abs] using hN n hn⟩

theorem negligible_refinement {f g e0 e1 : Nat → ℝ}
    (hg : Negligible g) (he0 : Negligible e0) (he1 : Negligible e1)
    (h : ∀ n, |f n| ≤ |g n| + e0 n + e1 n) : Negligible f := by
  apply negligible_of_eventually_abs_le
    (negligible_add (negligible_add (negligible_abs hg) he0) he1) 0
  intro n _
  exact (h n).trans (le_abs_self _)

theorem negligible_of_pointwise_bound {f e : Nat → ℝ}
    (he : Negligible e) (h : ∀ n, |f n| ≤ e n) : Negligible f := by
  apply negligible_of_eventually_abs_le he 0
  intro n _
  exact (h n).trans (le_abs_self _)

end NuSeal.PrimitiveLawRefinement
