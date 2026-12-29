import Paper.Foundations.Packing.JoinSoft

/-! # A quantitative split preserving every rank, with an explicit input window -/

noncomputable section
namespace BoundaryDomains.Corners

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V W : Type*} [Fintype V] [Fintype W] {w : ℝ}

theorem join_rank_window (G : SimpleGraph V) (H : SimpleGraph W) (F : Coeff)
    (hw : 0 < w) :
    let r := min (1/2) (w/4)
    let z := r^3 / (Fintype.card V + (1:ℝ))
    0 < z ∧ envelope F (graphJoin G H).Adj z ≤
      max (envelope .complex G.Adj w) (envelope .complex H.Adj w) ∧
    ∀ d (P : Table (V ⊕ W) d), Fits F (graphJoin G H).Adj z P →
      ∃ a b : ℕ, a + b = d ∧ ∃ X : Table V a, ∃ Y : Table W b,
        Fits .complex G.Adj w X ∧ Fits .complex H.Adj w Y ∧
          (∀ i, (X i).rank = (P (.inl i)).rank) ∧
          (∀ j, (Y j).rank = (P (.inr j)).rank) := by
  intro r z
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have h₁ : r ≤ 1/2 := min_le_left _ _
  have h₂ : r ≤ w/4 := min_le_right _ _
  have hr' : r < 1 := by linarith
  have hz : 0 < z := by unfold z; positivity
  have he : (Fintype.card V + (1:ℝ))*z = r^3 := by unfold z; field_simp
  have hc : (Fintype.card V:ℝ)*z ≤ r^3 := by linarith
  have hb : z ≤ r^2 := by
    have hv : 0 ≤ (Fintype.card V:ℝ)*z := by positivity
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr'.le)]
  have hd : 0 < 1 - r^2 := by nlinarith
  have hq : (z+r^2)/(1-r^2) ≤ w := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-r^2 by nlinarith) hw.le]
  refine ⟨hz,envelope_le hz.le fun d hd' P hp => ?_,?_⟩
  · obtain ⟨hl,_,h⟩ := fits_join_iff.mp hp
    obtain ⟨E,hE,hi,hj⟩ := separate_join (Q:=fun j => P (.inr j)) hl.proj h hr hc
    have hu : 0 ≤ (z+r^2)/(1-r^2) := div_nonneg (by positivity) hd.le
    exact join_split_bound hp hd' hE hr' hi hj (envelope_mono _ _ hu hq)
      (envelope_mono _ _ hu hq)
  intro d P hp
  obtain ⟨hl,hh,h⟩ := fits_join_iff.mp hp
  obtain ⟨E,hE,hi,hj⟩ := separate_join (Q:=fun j => P (.inr j)) hl.proj h hr hc
  have hC := Residual.complement hE
  obtain ⟨X,hX,hx⟩ := corner_compression hE hl hi hr'
  have hle (j : W) : ‖(1-(1-E))*P (.inr j)‖ ≤ r := by simpa using hj j
  obtain ⟨Y,hY,hy⟩ := corner_compression hC hh hle hr'
  have hsum : E.rank + (1-E).rank = d := by
    apply Nat.cast_injective (R:=ℂ)
    rw [Nat.cast_add,← hE.trace_eq_rank,← hC.trace_eq_rank,trace_sub,trace_one,Fintype.card_fin]
    ring
  exact ⟨_,_,hsum,X,Y,⟨hX.proj,hX.coeff,fun i j h => (hX.edge i j h).trans hq⟩,
    ⟨hY.proj,hY.coeff,fun i j h => (hY.edge i j h).trans hq⟩,hx,hy⟩

end BoundaryDomains.Corners
