import Paper.ProjectionRoot
import Paper.ProjectionVote

namespace NPOracle.ProjectionBucket

open BitEmit Complexity.ApproximateCounting Complexity.ApproximateCounting.Relative

variable {X : Type} {s : X → List Bool} {n p f : X → Nat}

/-- A positive level code is one plus the exponent, so adding three
incorporates the factor of sixteen before the integer root. -/
theorem number_writer (hn : Counts s n) (hp : Counts s p) (hf : Counts s f)
    (pos : ∀ x, 0 < p x)
    (a : ∀ x, Transcript ((poweredWidth (n x) (p x)+4)*(12*errorBits (n x) (p x) (f x)+1)))
    (ha : Writes s (fun x => List.ofFn (a x))) :
    Writes s (fun x => lowBits (n x+1) (boostedEstimate (p x) (Weak.estimate (votes (a x))))) := by
  let r := fun x => votes (a x)
  have width := powered_clock hn hp
  have bits := votes_clock width (error_clock hn hp hf) a ha
  have code := code_clock width r bits
  have len := hn.add (Counts.constant s 1)
  have copies (x) : 8 ≤ relativeCopies (p x) := by
    unfold relativeCopies
    have := pos x
    omega
  have nz (x) : relativeCopies (p x) ≠ 0 := by have := copies x; omega
  have fit (x) : Nat.nthRoot (relativeCopies (p x)) (2 ^ (levelCode (r x) + 3)) <
      2 ^ (n x + 1) := by
    rw [Nat.nthRoot_lt_iff (nz x),← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    have lt : (Weak.selectedLevel (r x)).val < poweredWidth (n x) (p x) + 4 :=
      (Weak.selectedLevel (r x)).isLt
    have bound : poweredWidth (n x) (p x) = n x * relativeCopies (p x) := Nat.mul_comm _ _
    have le := lt.trans_eq (congrArg (· + 4) bound)
    rw [Nat.add_mul,one_mul]
    have := copies x
    unfold levelCode
    split <;> omega
  have root := root_writer len (copies_clock hp) (code.add (Counts.constant s 3)) nz fit
  have nonempty := Tests.digit (f := r) bits
    (fun x => Weak.zeroLevel (poweredWidth (n x) (p x))) (Counts.constant _ 0)
  refine (Writes.branch nonempty root (zero_writer len)).eq fun x => ?_
  change (if r x (Weak.zeroLevel _) then lowBits _ _ else lowBits _ _) =
    lowBits _ (boostedEstimate (p x) (Weak.estimate (r x)))
  unfold boostedEstimate upperRootEstimate Weak.estimate levelCode
  split
  · rw [show (Weak.selectedLevel (r x)).val + 1 + 3 = (Weak.selectedLevel (r x)).val + 4 by omega,
      pow_add,mul_comm (2 ^ (Weak.selectedLevel (r x)).val)]
    rfl
  · rw [Nat.mul_zero,Nat.nthRoot_zero_right (nz x)]

end NPOracle.ProjectionBucket
