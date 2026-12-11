import Theoretical.Hierarchy.Toda.TodaVoteReadModel
import Theoretical.Hierarchy.Toda.TodaVoteSharp

namespace NPOracle.TodaVote

theorem read_mod (n b : Nat) : read (n % 2^(b+1)) b = read n b := by
  cases b <;> simp [read,Nat.testBit_mod_two_pow]

theorem read_correct {n b : Nat} {ans : Bool} (bound : n ≤ 2^b)
    (yes : ans = true → 2^b < 2*n) (no : ans = false → 2*n < 2^b) :
    read n b = ans := by
  cases b with
  | zero =>
    simp only [pow_zero] at *
    cases ans
    · rw [show n = 0 by have := no rfl; omega]; rfl
    · rw [show n = 1 by have := yes rfl; omega]; rfl
  | succ b =>
    rw [read]
    cases ans
    · have h := no rfl
      rw [Nat.testBit_lt_two_pow (show n < 2^(b+1) by omega),
        Nat.testBit_lt_two_pow (show n < 2^b by rw [pow_succ] at h; omega)]
      rfl
    · rcases bound.eq_or_lt with eq|lt
      · rw [eq,Nat.testBit_two_pow_self]; rfl
      · have h := yes rfl
        have d : n / 2^b = 1 := Nat.div_eq_of_lt_le
          (by rw [pow_succ] at h; omega) (by rw [pow_succ] at lt; omega)
        rw [Nat.testBit_lt_two_pow lt,Nat.testBit_eq_decide_div_mod_eq,d]
        rfl

theorem decide_majority {b : Nat} (f : Transcript b → Bool) (ans : Bool)
    (error : 3 * eventCount _ (fun x => f x ≠ ans) ≤ Fintype.card (Transcript b)) :
    read (eventCount _ (fun x => f x = true)) b = ans := by
  have card : Fintype.card (Transcript b) = 2^b := by simp
  have tot : eventCount (Transcript b) (fun _ => True) = 2^b := by simp [eventCount]
  have part : 2^b = eventCount _ (fun x => f x = true) +
      eventCount _ (fun x => f x ≠ true) := by
    rw [← tot]
    apply partition
    · intro a; simp
    · exact fun _ p q => q p
  rw [card] at error
  have pos : 0 < 2^b := Nat.two_pow_pos _
  refine read_correct ((bounded _).trans card.le) ?_ ?_
  · intro eq
    subst ans
    omega
  · intro eq
    subst ans
    rw [show (fun x => f x ≠ false) = (fun x => f x = true) by funext x; simp] at error
    omega

open BinaryResidue BitOracleTime BitOracleCount RawSATBatch SATQueryCertificate
  TodaExistential.Timed Polynomial

theorem one_count {L : List Bool → Prop} (h : RandomQuery.RandomReduction L parityLanguage) :
    ∃ f, InSharpP f ∧ ∃ b : Polynomial Nat, ∀ w : List Bool,
      read (f w) (b.eval w.length) = characteristic L w := by
  obtain ⟨G,b,err⟩ := h
  let p := BitMachineCompose.sizeBound (timedGenerator G)
  let m := p.comp (X+1+X+b)
  refine ⟨_,votes_sharp G m b,b,fun w => ?_⟩
  let q := fun r : Transcript (b.eval w.length) => G.generate (beforeInput w r)
  have size (r) : (q r).length ≤ m.eval w.length := by
    have le : (q r).length ≤ p.eval (beforeInput w r).length :=
      BitMachineCompose.output_length (timedGenerator G) _
    simpa only [m,eval_comp,eval_X,eval_one,eval_add,beforeInput,frame,List.length_append,
      ThresholdEncoding.unary_length,List.length_ofFn] using le
  let V := fun r => padded (m := m.eval w.length) (q r)
  have same : (fun r => eventCount _ (fun x => V r x = true) % 2 = 1) =
      (fun r => characteristic parityLanguage (q r) = true) := by
    funext r
    apply propext
    unfold V
    rw [padded_count _ (size r)]
    simp only [characteristic,decide_eq_true_eq,parityLanguage,
      ← raw_parity_witness_parity,beq_iff_eq]
  change read (votes V) _ = _
  rw [← read_mod,recover,same]
  exact decide_majority _ _ (err w)

end NPOracle.TodaVote
