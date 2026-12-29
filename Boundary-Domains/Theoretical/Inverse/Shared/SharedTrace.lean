import Theoretical.Inverse.Shared.NegativeRank
import Theoretical.Inverse.Shared.EffectBounds

/-! # Comparing the sum of the site ranks with the central trace -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

open Forms Rounding

theorem trace_sites (Y : Fin 5 → Square d) (hy : ∀ i, Effect (Y i))
    (U : Frame d) (z : Fin d → ℝ) (hz : ∀ k, z k ≤ 4) :
    (resolve U z).trace.re ≤ (∑ i, (Y i).rank : ℕ) +
      4 * (((∑ i, Y i) - resolve U z).rank : ℝ) := by
  have hs : (∑ i, Y i).PosSemidef := by
    rw [Fin.sum_univ_five]
    exact ((((hy 0).1.add (hy 1).1).add (hy 2).1).add (hy 3).1).add (hy 4).1
  have hd := (resolved_bound U z hz).add hs
  rw [show ((4:ℝ):ℂ) • (1:Square d) - resolve U z + ∑ i, Y i =
    ((4:ℝ):ℂ) • (1:Square d) - (resolve U z - ∑ i, Y i) by abel] at hd
  have he := one_sided_trace ((show IsHermitian (resolve U z) from
    resolve_star U z).sub hs.1) hd
  rw [trace_sub,Complex.sub_re,rank_symm] at he
  have hl : (∑ i, Y i).trace.re ≤ (∑ i, (Y i).rank : ℕ) := by
    rw [trace_sum,Complex.re_sum,Nat.cast_sum]
    exact sum_le_sum fun i _ => trace_rank (hy i)
  linarith

theorem central_spectrum (a : IntervalTest) (ha : Isolates a x)
    {X : Table SharedVar d} (hX : Feasible F X) :
    ∃ (U : Frame d) (z : Fin d → ℝ), eval X (centralTest a) = resolve U z ∧
      ∀ k, (a.lo : ℝ) ≤ z k ∧ z k ≤ a.hi := by
  obtain ⟨U,u,hu,hi⟩ := effect_spectrum (defect_effect (hX (.inr false)).1)
  refine ⟨U,fun k => a.lo + ((a.hi:ℝ)-a.lo)*u k,?_,fun k => ?_⟩
  · rw [central_value,hu,← resolve_add,← resolve_mul,resolve_const,resolve_const,
      Matrix.smul_mul,Matrix.one_mul]
    simp
  · have hl := sub_nonneg.mpr (ha.inside.1.trans ha.inside.2).le
    exact ⟨le_add_of_nonneg_right (mul_nonneg hl (hi k).1),by
      linarith [mul_le_mul_of_nonneg_left (hi k).2 hl]⟩

theorem shared_lower (a : IntervalTest) (ha : Isolates a x)
    {X : Table SharedVar d} (hX : Feasible F X) :
    x * d ≤ numerator (shared a) 0 X := by
  obtain ⟨U,z,he,hz⟩ := central_spectrum a ha hX
  have h₁ := trace_above U z (fun k => le_trans (by exact_mod_cast ha.left.le) (hz k).1)
    a ha (defect_effect (hX (.inr true)).1).1 (fun k => (hz k).1)
  have h₂ := trace_sites (fun i => defect (X (.inl i)))
    (fun i => defect_effect (hX (.inl i)).1) U z
    (fun k => (hz k).2.trans (by exact_mod_cast ha.right))
  have hx : x ≤ 5 := by
    have : (a.hi:ℝ) ≤ 4 := by exact_mod_cast ha.right
    linarith [ha.inside.2]
  rw [shared_charge,eval_plug _ _ _ U z he,he]
  push_cast at h₂ ⊢
  refine h₁.trans ?_
  have hh := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ)
    (resolve U (fun k => Polynomial.aeval (z k) a.poly) - defect (X (.inr true))).rank)
  linarith [Nat.cast_nonneg (α := ℝ) ((∑ i : Fin 5, defect (X (.inl i))) - resolve U z).rank]

end BoundaryDomains.Program
