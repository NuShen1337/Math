import Theoretical.Bounds.Expansion.UniformImage
import Theoretical.Bounds.Expansion.SmallImage

/-! # Summing the probabilities over both sets and all positive sizes -/

noncomputable section
namespace BoundaryDomains.Bounds.Expanders

open Finset Equiv
open scoped Classical

variable {a b s t n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem union_estimate {α β : Type} [DecidableEq β] {S : Finset α} {f : α → Finset β}
    {x : ℝ} (h : ∀ i ∈ S, ((f i).card : ℝ) ≤ x) :
    ((S.biUnion f).card : ℝ) ≤ S.card*x := by
  have hu : ((S.biUnion f).card : ℝ) ≤ ∑ i ∈ S, ((f i).card : ℝ) := by
    exact_mod_cast (card_biUnion_le (s := S) (t := f))
  apply hu.trans
  simpa using sum_le_sum h

theorem failures_bound (ι : Type) [Fintype ι] [DecidableEq ι] (hb : 2*b ≤ Fintype.card ι) :
    ((failures ι b).card : ℝ) ≤ (Fintype.card (Draw ι):ℝ) * (1/4:ℝ)^b := by
  let a := Fintype.card ι
  let t := b/10
  let N := (Fintype.card (Draw ι):ℝ)
  let q := ((b+t).choose b:ℝ) / (a.choose b:ℝ)
  have h : ((failures ι b).card : ℝ) ≤
      (a.choose b:ℝ) * ((a.choose t:ℝ) * (N*q^10)) := by
    unfold failures
    unfold a t
    rw [← card_univ (α := ι),← card_powersetCard,← card_powersetCard]
    apply union_estimate
    intro U hU
    apply union_estimate
    intro T hT
    have hu := (mem_powersetCard.mp hU).2
    have ht := (mem_powersetCard.mp hT).2
    rw [trapped_count,hu]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Nat.choose_le_choose b ((card_union_le U T).trans (by rw [hu,ht]))
  refine h.trans ?_
  have hr := ten_bound (s := b+t) (t := t) hb (by unfold t; omega) le_rfl
  calc
    _ = N * ((a.choose b:ℝ) * (a.choose t:ℝ) * q^10) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)

theorem quarter_sum (n : ℕ) :
    ∑ b ∈ range n, (1/4:ℝ)^(b+1) ≤ 1/3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ',pow_one]
    simp_rw [show ∀ i : ℕ, (1/4:ℝ)^(i+1+1) = (1/4:ℝ)^(i+1) * (1/4) from fun i => pow_succ _ _]
    rw [← sum_mul]
    linarith

theorem good_draw (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ π : Draw ι, ∀ b, 1 ≤ b → 2*b ≤ Fintype.card ι → π ∉ failures ι b := by
  let s := range (Fintype.card ι/2)
  let A := s.biUnion fun i => failures ι (i+1)
  have hc : (A.card:ℝ) < Fintype.card (Draw ι) := by
    calc
      _ ≤ ∑ i ∈ s, ((failures ι (i+1)).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := s) (t := fun i => failures ι (i+1)))
      _ ≤ ∑ i ∈ s, (Fintype.card (Draw ι):ℝ)*(1/4:ℝ)^(i+1) := by
        apply sum_le_sum
        intro i hi
        apply failures_bound
        have := mem_range.mp hi
        omega
      _ < _ := by
        rw [← mul_sum]
        have hp : 0 < (Fintype.card (Draw ι):ℝ) := by exact_mod_cast Fintype.card_pos
        exact mul_lt_of_lt_one_right hp ((quarter_sum _).trans_lt (by norm_num))
  have hs : A.card < (univ : Finset (Draw ι)).card := by rw [card_univ]; exact_mod_cast hc
  obtain ⟨π,_,hπ⟩ := exists_mem_notMem_of_card_lt_card hs
  refine ⟨π,fun b hb hc' he => hπ (mem_biUnion.mpr ⟨b-1,mem_range.mpr (by omega),?_⟩)⟩
  rwa [Nat.sub_add_cancel hb]

end BoundaryDomains.Bounds.Expanders
