import Paper.Bounds.RankPatterns.TupleFrontier

/-! # Bounds for the number of first windows and strict scalar increases -/

noncomputable section
namespace BoundaryDomains.Bounds.Patterns

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type} {F : Coeff} {E : V → V → Prop}
  {d n : ℕ} {P Q : Table V d} {A : Square d} {z w : ℝ} {r s : V → ℕ}

variable [Fintype V]

theorem window_count (F : Coeff) (E : V → V → Prop) (d : ℕ) :
    let W := threshold F E d '' {r | ∀ i, r i ≤ d}
    W.Finite ∧ W.ncard ≤ (d+1)^Fintype.card V := by
  obtain ⟨hf,hc⟩ := bounded_patterns (d := d) (S := {r : V → ℕ | ∀ i, r i ≤ d})
    (fun _ h => h)
  exact ⟨hf.image _,(Set.ncard_image_le hf).trans hc⟩

theorem strict_increases (F : Coeff) (E : V → V → Prop) (d : ℕ)
    (t : Fin (n+1) → ℝ) (ht : ∀ i, 0 ≤ t i)
    (h : StrictMono fun i => optimum F E d (t i)) :
    n ≤ Fintype.card V * d := by
  have hb (i : Fin (n+1)) : peakRank F E (t i) d ≤ Fintype.card V * d := by
    obtain ⟨P,_,hp⟩ := peakRank_attained F E d (ht i)
    rw [← hp]
    exact totalRank_le P
  let f : Fin (n+1) → Fin (Fintype.card V * d+1) :=
    fun i => ⟨peakRank F E (t i) d,Nat.lt_succ_of_le (hb i)⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he : peakRank F E (t i) d = peakRank F E (t j) d := congrArg Fin.val hij
    apply h.injective
    change optimum F E d (t i) = optimum F E d (t j)
    rw [optimum_eq_peakRank F E d (ht i),optimum_eq_peakRank F E d (ht j),he]
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin,Fintype.card_fin] at hc
  omega

end BoundaryDomains.Bounds.Patterns
