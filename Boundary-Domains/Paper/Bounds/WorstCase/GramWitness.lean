import Theoretical.Bounds.WorstCase.ClusterSize
import Theoretical.Bounds.WorstCase.Enlargement
import Paper.Bounds.Sparse.SparseInput

/-! # Placing the matching obstruction in the exact input class -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W K : Type} [RCLike K] {n k p d m s Δ R : ℕ} {Φ ε : ℝ} {r : V → ℕ}

open Sparse

theorem gram_witness (K : Type) [RCLike K] (hk : 2 ≤ k) (hc : k*(k-1) ≤ n)
    (hs : 2 ≤ s) (hΔ : 21 ≤ Δ) (hR : 1 ≤ R) (he : 0 ≤ ε) :
    ∃ m ∈ gramValues K s Δ n R ε,
      (k:ℝ)*R / (1 + (k-1:ℝ) * (24*4000*20*ε)) ≤ (m:ℝ) := by
  obtain ⟨T,X,hT,hL,hD,hN,hX,-,h⟩ := gram_obstruction K hk hR
  let G := fun a : Fin k × Fin k => ({a,a.swap} : Finset (Fin k × Fin k))
  have hsize (a) (_ : a ∈ off k) : (G a).card ≤ s :=
    (card_insert_le _ _).trans (by rw [card_singleton]; exact hs)
  obtain ⟨A,hA,hf⟩ := active_test (off k) (neighbors T) G
    (fun a ha h => (hN a ha a h).2.1 rfl) (fun a ha b _ h => (hN a ha b h).2.2)
    (fun a ha => (hD a ha).trans hΔ) (fun a _ => mem_insert_self _ _) hsize
  let Z : Frames K (k*R) (fun _ : ↥(off k) => R) := fun a => X a.val
  have hZ : Ortho Z := fun v => (hX _ v.property).1
  have hv : 0 < (off k).card := by rw [hL]; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨v,hv⟩ := card_pos.mp hv
  obtain ⟨m,hm,hc'⟩ := gram_enlargement (n := n) A Z hZ ⟨v,hv⟩
    (by rw [Fintype.card_coe,hL]; exact hc) (by omega) hR he
  let q := gramCost A Z ε
  obtain ⟨Y,hY,ht⟩ := gram_attained A hZ he
  let W := fun a : Fin k × Fin k => if ha : a ∈ off k then Y ⟨a,ha⟩ else 0
  have hw (a) (ha : a ∈ off k) : W a = Y ⟨a,ha⟩ := by simp [W,ha]
  refine ⟨m,hm,le_trans (h ε he q W ?_ ?_) (Nat.cast_le.mpr hc')⟩
  · intro a ha
    have hn : a.swap ∈ neighbors T a := port_iff.mpr (Or.inl rfl)
    have hb := (hN _ ha _ hn).1
    have heq : G a = G a.swap := by simp [G,Finset.pair_comm]
    rw [hw _ ha,hw _ hb]
    exact ⟨hY _,(ht ⟨a,ha⟩ ⟨a.swap,hb⟩ ((hA _ _).mpr hn)).1 ((hf _ _).mpr heq)⟩
  · intro i e h₁
    have ha : (i,e.1) ∈ off k := by simp [off,(hT.endpoints i e h₁).1]
    have hb : (i,e.2) ∈ off k := by simp [off,(hT.endpoints i e h₁).2]
    have hn : (i,e.2) ∈ neighbors T (i,e.1) := port_iff.mpr (.inr ⟨rfl,.inl h₁⟩)
    rw [hw _ ha,hw _ hb]
    exact (ht ⟨_,ha⟩ ⟨_,hb⟩ ((hA _ _).mpr hn)).2

theorem gram_lower (K : Type) [RCLike K] (hn : 2 ≤ n) (hs : 2 ≤ s) (hΔ : 21 ≤ Δ)
    (hR : 1 ≤ R) (he : 0 ≤ ε) :
    ∃ m ∈ gramValues K s Δ n R ε, (R:ℝ) * scale n ε / (2+24*4000*20) ≤ (m:ℝ) := by
  obtain ⟨k,hk,hc,hu⟩ := cluster_size (n := n) 1 le_rfl (by simpa using hn)
  rw [one_mul] at hc
  rw [Nat.cast_one,mul_one] at hu
  obtain ⟨m,hm,hl⟩ := gram_witness K hk hc hs hΔ hR he
  have h := scale_obstruction (a := 24*4000*20) (by norm_num) (by norm_num) hk hu he
  refine ⟨m,hm,le_trans ?_ hl⟩
  simpa only [← mul_div_assoc,mul_comm (R:ℝ) (k:ℝ)] using
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg R)

end BoundaryDomains.Bounds.Worst
