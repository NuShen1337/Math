import Theoretical.Bounds.AlgebraicFrames.SampleBlocks

/-! # Simultaneous orthogonality and tested cross-block identities -/

noncomputable section
namespace BoundaryDomains.Bounds.AlgFrame

open Finset Filter Topology
open scoped Classical ComplexOrder

open FiniteTest Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type*} {K : Type} [RCLike K] {m d : ℕ} {r : V → ℕ}

def atOrder (n : ℕ) (Y : Frames K m r) : Frames K m r :=
  fun v => block n (Y v)

theorem samples_ortho [Finite V] {Y : Frames K m r} (ho : Ortho Y) :
    ∀ᶠ n in atTop, Ortho (atOrder n Y) := by
  unfold Ortho
  refine eventually_all.mpr fun v => ?_
  filter_upwards [gram (Y v) (Y v),fixed_I (K := K) (r v)] with n h hn
  rw [ho v,hn] at h
  exact h.symm

theorem samples_cross (Y : Frames K m r) (e : V × V) :
    ∀ᶠ n in atTop, block n (cross Y e) = cross (atOrder n Y) e := gram _ _

theorem samples_interval {a b c : ℝ} (ha : IsAlgebraic ℚ a) (hc : IsAlgebraic ℚ c)
    (h : a ≤ b ∧ b ≤ c) : ∀ᶠ n in atTop, a ≤ atIndex n b ∧ atIndex n b ≤ c := by
  filter_upwards [fixed ha,fixed hc,order h.1,order h.2] with n h₁ h₂ h₃ h₄
  exact ⟨h₁ ▸ h₃,h₂ ▸ h₄⟩

theorem samples_radial {X : Frames K d r} {Y : Frames K m r} {e : V × V} {t : ℝ}
    (hx : ∀ i j, IsAlgebraic ℚ (cross X e i j)) (h : cross Y e = t • cross X e) :
    ∀ᶠ n in atTop, cross (atOrder n Y) e = atIndex n t • cross X e := by
  filter_upwards [samples_cross Y e,block_scale t (cross X e),fixed_block hx] with n h₁ h₂ h₃
  rw [← h₁,h,h₂,h₃]

theorem algebraic_cross {X : Frames K d r}
    (hx : ∀ v i j, IsAlgebraic ℚ (X v i j)) (e : V × V) (i : Fin (r e.1)) (j : Fin (r e.2)) :
    IsAlgebraic ℚ (cross X e i j) := by
  obtain ⟨n,hn,hu,hv⟩ := ((samples_cross X e).and
    ((fixed_block (hx e.1)).and (fixed_block (hx e.2)))).exists
  have he : block n (cross X e) = cross X e := by
    rw [hn]
    simp only [cross,atOrder,hu,hv]
  rw [← he]
  exact alg_entry n _

end BoundaryDomains.Bounds.AlgFrame
