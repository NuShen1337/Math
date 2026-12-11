import Paper.ProjectionCollapse

namespace NPOracle.ProjectionBucket

open BitEmit Complexity Complexity.ApproximateCounting Complexity.PairwiseIndependentHash
open Complexity.ApproximateCounting.Relative RawSATBatch TodaExistential.Timed BitOracleTime

theorem ratio_gap {T : Type} [DecidableEq T] (a z : Finset T) (p : Nat)
    (nonempty : a.Nonempty) (ratio : (p+1)*z.card ≤ p*a.card) :
    (a ∪ z).Nonempty ∧ 4*(2*p+1)*z.card + 4*(a ∪ z).card ≤ 4*(2*p+1)*a.card := by
  refine ⟨nonempty.mono Finset.subset_union_left,?_⟩
  have le := Finset.card_union_le a z
  rw [Nat.add_mul,one_mul] at ratio
  simp only [Nat.mul_assoc,Nat.add_mul,one_mul]
  omega

/-- A factor of 1 + 1/p suffices, including a zero count on the losing side. -/
theorem ratio_batch (n p l : Polynomial Nat)
    (R : (w : List Bool) → Bool → Transcript (n.eval w.length) → Transcript (l.eval w.length) → Prop)
    (check : ∀ {X : Type} {t : X → List Bool} (w : X → List Bool) (b : X → Bool)
      (x : ∀ i, Transcript (n.eval (w i).length)) (y : ∀ i, Transcript (l.eval (w i).length)),
      Writes t w → Tests t b → Writes t (fun i => List.ofFn (x i)) →
      Writes t (fun i => List.ofFn (y i)) → Checks t (fun i => R (w i) (b i) (x i) (y i)))
    (L : List Bool → Prop) (cut : Nat)
    (gap : ∀ w : List Bool, cut ≤ w.length →
      let b := characteristic L w
      let a := projected (R w b)
      let z := projected (R w (!b))
      0 < p.eval w.length ∧ a.Nonempty ∧
        (p.eval w.length+1)*z.card ≤ p.eval w.length*a.card) :
    InBPPNPBatch L := by
  apply exclusive_batch n (Polynomial.C 4 * (Polynomial.C 2 * p + 1)) l R check L cut
  intro w hw
  obtain ⟨_,ha,hz⟩ := gap w hw
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_one]
  exact ⟨by omega,ratio_gap _ _ _ ha hz⟩

end NPOracle.ProjectionBucket
