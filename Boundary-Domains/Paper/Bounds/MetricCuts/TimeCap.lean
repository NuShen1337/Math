import Paper.Bounds.MetricCuts.IntegratedCost
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The finite-time cap from dissipation and integration over heights -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

theorem value_antitone (hq : IsPath P Q) (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i)) :
    AntitoneOn (fun t => value P (Q t)) (Set.Ici (0:ℝ)) := by
  have hd (s : ℝ) (hs : 0 ≤ s) := dissipates hq hs (hp s hs)
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s =>
    (-2/(totalRank P:ℝ)) * dissipation (Q s)) (convex_Ici _)
  · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
  · exact fun s hs => (hd s (Set.mem_Ici.mp (interior_subset hs))).hasDerivWithinAt
  intro s _
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (by norm_num) (by positivity)) (sum_nonneg fun _ _ => energy_nonneg _)

theorem last_le_mean (hq : IsPath P Q) (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i))
    (ht : 0 < T) : value P (Q T) ≤ average P Q T := by
  have hc : ContinuousOn (fun s => value P (Q s)) (Set.Icc (0:ℝ) T) := fun s hs =>
    (dissipates hq hs.1 (hp s hs.1)).continuousAt.continuousWithinAt
  have hh := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht.le
    (intervalIntegrable_const (c := value P (Q T))) (hc.intervalIntegrable_of_Icc ht.le)
    (fun s hs => value_antitone hq hp (Set.mem_Ici.mpr hs.1) (Set.mem_Ici.mpr ht.le) hs.2)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hh
  rw [average,le_inv_mul_iff₀ ht]
  exact hh

theorem time_cap (hp : Fits .complex E 0 P) (hq : IsPath P Q)
    (hc : ∀ t ≥ 0, ∀ i, IsProjection (Q t i))
    (hr : ∀ t ≥ 0, ∀ i, (Q t i).rank = (P i).rank)
    (hg : 0 < totalRank P) (hz : 0 < z) (ht : 0 < T) :
    value P (Q T) ≤ capped .complex E d z + Real.log (1+1/z)/T :=
  (last_le_mean hq hc ht).trans (average_bound hp hq hc hr hg hz ht)

end BoundaryDomains.Bounds.Flow
