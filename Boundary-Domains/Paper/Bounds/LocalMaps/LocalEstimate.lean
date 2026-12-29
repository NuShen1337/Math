import Paper.Bounds.Frames.SymmetricFrames
import Theoretical.Bounds.Distances.Color
import Theoretical.Bounds.SoftDistance.MeanSquare
import Theoretical.Bounds.SoftDistance.NearHeight
import Theoretical.Bounds.SoftDistance.DilateLengths

/-! # Recentered inputs near the equilateral case -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {V E : Type} [Fintype E] {l r j : E → V}
  {q : Block ℝ k 1} {W : E → Weight A}
variable [Fintype V] {d s : ℕ} {Φ ε η : ℝ} {G : Worst.Test V s Δ}
  {X : V → Block ℝ d 1}

theorem close_output (hΦ : 1 ≤ Φ) (hx : Worst.Aspect X Φ)
    (he : 0 < ε) (he' : ε ≤ 1) (hsoft : ∀ u v, v ∈ G.adj u → G.fixed u v = false) :
    ∃ Z : V → Block ℝ (closeHeight Δ Φ ε) 1, Worst.MetricFits G X Z ε := by
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨fun _ => 0,fun u => (h.false u).elim⟩
  | inr h =>
    let D := fun u => insert u (G.adj u)
    have hc : Covers D (labelPairs G) := by
      refine ⟨fun u => mem_insert_self _ _,fun e he => ?_⟩
      have ha := label_adj.mp he
      exact ⟨mem_insert_of_mem (G.symmetric _ _ ha),mem_insert_of_mem ha⟩
    have hd (u : V) : (D u).card ≤ 1+1*Δ := by
      unfold D
      have := G.degree u
      have := card_insert_le u (G.adj u)
      omega
    have hr (u : V) : groupRank (r:=fun _ => 1) (lifted X) id u ≤ 1 := by
      exact group_rank_le (r:=fun _ => 1) (lifted X) id (fun v => {v}) (fun _ => mem_singleton_self _)
        (s:=1) (fun _ => le_of_eq (card_singleton _)) (R:=1) (fun _ => le_rfl) u
    obtain ⟨η,hη,hcost,hm⟩ := near_height hΦ he Δ
    obtain ⟨Y,θ,_,hh,ht⟩ := grouped_blocks (r:=fun _ => 1) (lifted X) id D (labelPairs G)
      hc (group_load hr hd) hη hm
    have hY (u : V) : energy (Y u) = energy (lifted X u) :=
      congrArg (fun A : Block ℝ 1 1 => RCLike.re A.trace) (hh u u rfl)
    refine finish_squared hΦ hx he he' hsoft Y ?_
    intro u v huv
    have hn : u ≠ v := by
      intro h
      subst v
      exact G.loopless u huv
    obtain ⟨hl,hu,hc'⟩ := ht u v (label_adj.mpr huv)
    change (Y u)ᴴ * Y v = θ (u,v) • ((lifted X u)ᴴ * lifted X v) at hc'
    have hb : pair (Y u) (Y v) = θ (u,v) * pair (lifted X u) (lifted X v) := by
      unfold pair
      rw [hc',trace_smul]
      rfl
    rw [← lifted_diff X u v,energy_diff,energy_diff,hY,hY,hb]
    simp only [id_eq] at hl hu
    have htheta : |1-θ (u,v)| ≤ η := by
      rw [abs_of_nonneg (sub_nonneg.mpr hu)]
      linarith
    have hval := mul_le_mul htheta (lifted_cross hΦ hx u v hn) (abs_nonneg _) hη.le
    rw [← abs_mul,abs_le] at hval
    rw [abs_le]
    constructor <;> linarith only [hval.1,hval.2,hcost]

end BoundaryDomains.Bounds.Local
