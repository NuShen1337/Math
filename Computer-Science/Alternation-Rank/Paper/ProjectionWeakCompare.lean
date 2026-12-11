import Paper.ProjectionDecision
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

namespace NPOracle.ProjectionBucket

open Complexity.ApproximateCounting Complexity.ApproximateCounting.Relative

theorem boostedEstimate_mono (p : Nat) : Monotone (boostedEstimate p) := by
  intro x y h
  unfold boostedEstimate upperRootEstimate
  by_cases hz : relativeCopies p = 0
  · rw [hz]
    exact le_rfl
  exact (Nat.le_nthRoot_iff hz).mpr
    (((Nat.le_nthRoot_iff hz).mp le_rfl).trans (Nat.mul_le_mul_left _ h))

theorem weak_lt_of_boosted_lt {p x y : Nat}
    (h : boostedEstimate p x < boostedEstimate p y) : x < y :=
  lt_of_not_ge fun hge => h.not_ge (boostedEstimate_mono p hge)

/-- Compare the power estimates before taking integer roots. -/
def weakEstimate {n : Nat} (p d : Nat) (S : Finset (Transcript n))
    (s : Transcript (seedWidth n p d)) : Nat :=
  Weak.hashingEstimate (errorBits := errorBits n p d) (cartesianPower S (relativeCopies p)) s

/-- Both estimates can share the same random bits. No lower bound on
the density of the union in the ambient cube is needed. -/
theorem weak_decision_error {n : Nat} {W : Type} (R : Bool → Transcript n → W → Prop)
    (b : Bool) (p : Nat) (hp : 0 < p)
    (hu : (projected (R b) ∪ projected (R (!b))).Nonempty)
    (gap : p * (projected (R (!b))).card +
      4 * (projected (R b) ∪ projected (R (!b))).card ≤ p * (projected (R b)).card) :
    10 * eventCount (Transcript (seedWidth n p 5)) (fun s =>
      decide (weakEstimate p 5 (projected (R false)) s <
        weakEstimate p 5 (projected (R true)) s) ≠ b) ≤
      Fintype.card (Transcript (seedWidth n p 5)) := by
  classical
  let T := Transcript (seedWidth n p 5)
  let est := fun j (s : T) => weakEstimate p 5 (projected (R j)) s
  let bad := fun j (s : T) => ¬IsRelativeApproximation p (projected (R j)).card (boostedEstimate p (est j s))
  let err := fun s : T => decide (est false s < est true s) ≠ b
  let E := fun (f : T → Prop) => Finset.univ.filter f
  have sub : E err ⊆ E (bad b) ∪ E (bad (!b)) := by
    intro s hs
    simp only [E,Finset.mem_filter,Finset.mem_univ,true_and] at hs
    have wrong := hs
    simp only [E,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    by_contra! h
    have cmp := weak_lt_of_boosted_lt (compare_counts (Finset.card_le_card Finset.subset_union_left)
      (Finset.card_le_card Finset.subset_union_right) (Finset.card_pos.mpr hu) gap
      (not_not.mp h.1) (not_not.mp h.2))
    unfold err at wrong
    cases b
    · exact wrong (decide_eq_false (Nat.not_lt_of_le cmp.le))
    · exact wrong (decide_eq_true cmp)
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have bound (j) : 32 * (E (bad j)).card ≤ Fintype.card T := projected_error (R j) p 5 hp
  change 10 * (E err).card ≤ Fintype.card T
  have left := bound b
  have right := bound (!b)
  omega

end NPOracle.ProjectionBucket

