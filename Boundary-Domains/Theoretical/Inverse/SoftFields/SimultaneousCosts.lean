import Theoretical.Inverse.SoftFields.DoubledSpectrum
import Theoretical.Inverse.SoftFields.DenseOrthogonal

/-! # A simultaneous rational realization in any wider window -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ} {V J : Type*} {s t : ℝ}
variable [Fintype J]

theorem rational_costs (L : J → Expr V) {X : Table V d} (hx : Feasible .complex X)
    (hs : 0 ≤ s) (ht : s < t) :
    ∃ A : Table V (d+d), Feasible .rational A ∧
      ∀ j, badCount (eval A (L j)) t ≤ badCount (eval X (L j)) s * 2 := by
  have hu (v) : (realify (X v))ᴴ * realify (X v) = 1 := by
    rw [← realify_star,← realify_mul,← star_eq_conjTranspose,(hx v).1.1,Payment.double_one]
  choose Y hy he using fun v => Alignment.rational_orthogonal
    (Payment.double_entries (X v)) (hu v)
  let A := fun n v => Y v n
  have hm : Tendsto A atTop (𝓝 (fun v => realify (X v))) := tendsto_pi_nhds.mpr hy
  have ho : ∀ᶠ n in atTop, ∀ j,
      ‖eval (A n) (L j) - realify (eval X (L j))‖ < t-s := by
    refine eventually_all.mpr fun j => ?_
    have ha := ((eval_continuous _ (L j)).tendsto _).comp hm
    rw [doubled_eval] at ha
    simpa only [Function.comp_def,dist_eq_norm] using
      ha.eventually (Metric.ball_mem_nhds _ (sub_pos.mpr ht))
  obtain ⟨n,hn⟩ := ho.exists
  exact ⟨A n,fun v => he v n,fun j => doubled_correction hs (hn j)⟩

theorem price_in_field (F : Coeff) (L : J → Expr V) (hd : 0 < d)
    (hs : 0 ≤ s) (ht : s < t) :
    price F L (d+d) t ≤ price .complex L d s := by
  obtain ⟨X,hx,hg⟩ := price_attained .complex L d s
  obtain ⟨A,ha,hb⟩ := rational_costs L hx hs ht
  have hf : Feasible F A := by
    refine fun v => ⟨(ha v).1,fun i j => ?_⟩
    obtain ⟨q,hq⟩ := (ha v).2 i j
    rw [hq]
    exact F.rational_scalar _
  have hn : numerator L t A ≤ numerator L s X * 2 := by
    rw [numerator,numerator,Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => hb j
  rw [← hg]
  refine (price_le L t hf).trans ?_
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hr : (numerator L t A:ℝ) ≤ (numerator L s X:ℝ) * 2 := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ (d:ℝ) by positivity)]

end BoundaryDomains.Program
