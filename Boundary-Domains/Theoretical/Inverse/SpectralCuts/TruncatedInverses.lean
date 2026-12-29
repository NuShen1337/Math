import Theoretical.Inverse.SpectralCuts.SupportLimits

/-! # Truncated inverses approach the support trace -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B : R} {m n : ℕ}

theorem FiniteFactor.cuts_trace (F : FiniteFactor τ) (hn : ∀ a, ‖a‖ = leftNorm τ a)
    (ha : 0 ≤ A) {S : R} (hs : LimitTwo τ (softCut A) S)
    {ε : ℝ} (hε : 0 < ε) : ∃ Y, IsStarProjection (Y*A) ∧ (τ S).re < (τ (Y*A)).re + ε := by
  obtain ⟨P,hp,hfix,hl⟩ := F.high_cuts hn ha
  obtain ⟨k,hk⟩ := ((hs.trace F).eventually
    (lt_mem_nhds (show (τ S).re - ε/2 < (τ S).re by linarith))).exists
  have ht : LimitTwo τ (fun n => softCut A k * P n) (softCut A k) := by
    simpa only [← mul_assoc,cutInverse_right ha] using hl.mul_left F (cutInverse A k)
  obtain ⟨n,hh⟩ := ((ht.trace F).eventually
    (lt_mem_nhds (show (τ (softCut A k)).re - ε/2 < (τ (softCut A k)).re by linarith))).exists
  refine ⟨P n * cutInverse A n,?_⟩
  rw [mul_assoc,cutInverse_right ha,hfix]
  refine ⟨hp n,?_⟩
  have hh' := F.compressed_trace (hp n) (F.cut_ball hn ha k)
  change (τ S).re - ε/2 < (τ (softCut A k)).re at hk
  change (τ (softCut A k)).re - ε/2 < (τ (softCut A k * P n)).re at hh
  linarith

theorem FiniteFactor.positive_cuts (F : FiniteFactor τ) (hn : ∀ a, ‖a‖ = leftNorm τ a)
    (ha : 0 ≤ A) : ∃ S, IsStarProjection S ∧ A*S = A ∧ (∀ Y, A*Y = 0 → S*Y = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ Y, IsStarProjection (Y*A) ∧ (τ S).re < (τ (Y*A)).re + ε := by
  obtain ⟨S,_,h⟩ := F.cut_converges hn ha
  obtain ⟨hp,hfix,hk⟩ := F.support_by_limit hn ha h
  exact ⟨S,hp,hfix,hk,fun _ he => F.cuts_trace hn ha h he⟩

end BoundaryDomains.Tracial
