import Paper.Foundations.Clipping.FixedThreshold
import Paper.Foundations.Packing.JoinStrict

/-! # Reversing the gap signal by a second connected join -/

noncomputable section
namespace BoundaryDomains.Clip

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {F : Coeff}
variable {k m n d s B : ℕ} {z t : ℝ}

theorem cross_connected (G : SimpleGraph V) (H : SimpleGraph W) [Nonempty V] [Nonempty W] :
    (graphJoin G H).Connected := by
  let i : W := Classical.arbitrary W
  let j : V := Classical.arbitrary V
  have he (x : V) (y : W) : (graphJoin G H).Reachable (.inl x) (.inr y) :=
    (join_cross x y).reachable
  refine SimpleGraph.Connected.mk ?_
  rintro (x|u) (y|v)
  · exact (he x i).trans (he y i).symm
  · exact he x v
  · exact (he y u).symm
  · exact (he j u).symm.trans (he j v)

variable [Fintype V] [Fintype W]

theorem reverse_signal (h : unitValues G B) (X : SimpleGraph W)
    (hm : soft .complex X.Adj ≤ m) :
    let Z := graphJoin (X ⊕g isolated B) (G ⊕g isolated m)
    Z.Connected ∧ soft .complex Z.Adj = m + (B:ℝ) ∧
      gap Z = min 1 ((m:ℝ) - strict .complex X.Adj) := by
  intro Z
  have hv := h.2.1
  have hv' : Nonempty (Fin B) := ⟨⟨0,h.1⟩⟩
  have hz : soft .complex Z.Adj = m + (B:ℝ) := by
    unfold Z
    rw [soft_join,soft_add,soft_add,h.2.2.2,(isolated_endpoints _ _).2,
      (isolated_endpoints _ _).2,max_eq_right (by linarith)]
    ring
  refine ⟨cross_connected _ _,hz,?_⟩
  rw [gap,hz]
  unfold Z
  rw [strict_join,strict_add,strict_add,h.2.2.1,(isolated_endpoints _ _).1,
    (isolated_endpoints _ _).1]
  rcases le_total ((m:ℝ)-strict .complex X.Adj) 1 with hle|hle
  · rw [min_eq_right hle,max_eq_left (by linarith)]
    ring
  · rw [min_eq_left hle,max_eq_right (by linarith)]
    ring

theorem two_promises (h : unitValues G B) (X : SimpleGraph W)
    (hm : soft .complex X.Adj ≤ m) :
    ∃ (Y Z : Type) (_ : Fintype Y) (_ : Fintype Z) (J : SimpleGraph Y) (L : SimpleGraph Z),
      J.Connected ∧ L.Connected ∧
      (strict .complex X.Adj = m → gap J = 1 ∧ gap L = 0) ∧
      (soft .complex X.Adj ≤ (m:ℝ)-1 → gap J = 0 ∧ gap L = 1) := by
  obtain ⟨Y,hY,J,hc,ha,hb⟩ := lower_signal h X m
  obtain ⟨hd,_,he⟩ := reverse_signal h X hm
  have hs := strict_le_soft .complex X.Adj
  refine ⟨Y,_,hY,inferInstance,J,_,hc,hd,?_,?_⟩
  · intro hx
    exact ⟨ha (le_antisymm hm (hx.ge.trans hs)),by rw [he,hx]; norm_num⟩
  · intro hx
    exact ⟨hb hx,he.trans (min_eq_left (by linarith))⟩

end BoundaryDomains.Clip
