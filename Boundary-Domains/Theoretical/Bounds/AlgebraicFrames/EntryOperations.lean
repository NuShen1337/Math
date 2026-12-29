import Theoretical.Bounds.AlgebraicFrames.FrameEntries

/-! # One sequence preserves each finite list of scalar operations -/

noncomputable section
namespace BoundaryDomains.Bounds.AlgFrame

open Finset Filter Topology
open scoped Classical ComplexOrder

open FiniteTest Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type*} {K : Type} [RCLike K] {m d : ℕ} {r : V → ℕ}

open RCLike

theorem entry_add (x y : K) :
    ∀ᶠ n in atTop, entry n (x+y) = entry n x + entry n y := by
  filter_upwards [plus (re x) (re y),plus (im x) (im y)] with n ha hb
  simp only [entry,map_add,ha,hb]
  ring

theorem entry_star (x : K) : ∀ᶠ n in atTop, entry n (star x) = star (entry n x) := by
  filter_upwards [parts (star x),parts x,minus (im x)] with n ha hb hc
  apply RCLike.ext
  · rw [ha.1,star_def,conj_re,conj_re,hb.1]
  rw [ha.2,star_def,conj_im,conj_im,hb.2,hc]

theorem entry_mul (x y : K) :
    ∀ᶠ n in atTop, entry n (x*y) = entry n x * entry n y := by
  filter_upwards [parts (x*y),parts x,parts y,
    subtract (re x*re y) (im x*im y),plus (re x*im y) (im x*re y),
    times (re x) (re y),times (im x) (im y),times (re x) (im y),times (im x) (re y)]
    with n ha hb hc h₁ h₂ h₃ h₄ h₅ h₆
  apply RCLike.ext
  · rw [ha.1,mul_re,mul_re,hb.1,hb.2,hc.1,hc.2,h₁,h₃,h₄]
  rw [ha.2,mul_im,mul_im,hb.1,hb.2,hc.1,hc.2,h₂,h₅,h₆]

theorem entry_scale (t : ℝ) (x : K) :
    ∀ᶠ n in atTop, entry n (t • x) = atIndex n t • entry n x := by
  filter_upwards [parts (t • x),parts x,times t (re x),times t (im x)] with n ha hb hc hd
  apply RCLike.ext
  · rw [ha.1,smul_re,smul_re,hb.1,hc]
  rw [ha.2,smul_im,smul_im,hb.2,hd]

theorem entry_sum {ι : Type*} (s : Finset ι) (x : ι → K) :
    ∀ᶠ n in atTop, entry n (∑ i ∈ s, x i) = ∑ i ∈ s, entry n (x i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (fixed_entry (x := (0:K)) isAlgebraic_zero)
  | @insert i s hi ih =>
    filter_upwards [entry_add (x i) (∑ j ∈ s,x j),ih] with n h hn
    rw [sum_insert hi,h,hn,sum_insert hi]

end BoundaryDomains.Bounds.AlgFrame
