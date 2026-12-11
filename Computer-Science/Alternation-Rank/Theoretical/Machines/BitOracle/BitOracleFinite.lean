import Theoretical.Machines.BitOracle.BitOracleFiniteTrace
import Theoretical.Hierarchy.Advice.RandomQueryClosure

namespace NPOracle.BitOracleFinite

open Turing StateTransition Polynomial BitOracleTime BitOracleReplay BitOracleRepeat

noncomputable section

variable (M : Machine) (L : List Bool → Prop) (cut : Nat)

open RawSATBatch

private theorem lookup_agrees (K : List Bool → Prop) (n : Nat) (rev : List Bool)
    (same : ∀ s : List Bool, s.length = n + rev.length → (L s ↔ K s)) :
    lookup M L n rev = lookup M K n rev := by
  induction n generalizing rev with
  | zero =>
    have eq : characteristic L rev.reverse = characteristic K rev.reverse := by
      apply Bool.eq_iff_iff.mpr
      simp only [characteristic,decide_eq_true_eq]
      exact same _ (by simp)
    simp only [lookup,eq]
  | succ n ih =>
    rw [lookup,lookup,ih (true::rev),ih (false::rev)]
    all_goals intro s h; apply same; simp only [List.length_cons] at h; omega

/-- The entire inspection program depends only on the finite restriction
of the language to words strictly shorter than the cutoff. -/
theorem finite_table (K : List Bool → Prop) (same : ∀ s : List Bool, s.length < cut → (L s ↔ K s)) :
    inspect M L cut 0 = inspect M K cut 0 := by
  suffices ∀ n j, n+j = cut → inspect M L n j = inspect M K n j from this cut 0 rfl
  intro n
  induction n with
  | zero => intro j _; rfl
  | succ n ih =>
    intro j h
    rw [inspect,inspect,ih (j+1) (by omega),lookup_agrees M L K j []]
    intro s size
    apply same; simp only [List.length_nil] at size; omega

private theorem result {A : Machine} {O : List Bool → Bool} {input : List Bool} {t : Nat}
    {qs : List (List Bool)} {b : Bool} (ran : Reports A O input t qs b) : DecidesOn A O input t b := by
  obtain ⟨c,trace,halt,out⟩ := ran
  exact ⟨c,trace.to_run,halt,out⟩

theorem adaptive_iff : EventuallyBPPWithSAT L ↔ BPPWithSAT L := by
  constructor
  · rintro ⟨k,A,p,t,works⟩
    refine ⟨machine A L k,p,t+C 2,fun word => ?_⟩
    rw [eval_add,eval_C]
    by_cases h : k ≤ word.length
    · obtain ⟨out,runs,err⟩ := works word h
      refine ⟨out,fun tape => ?_,err⟩
      obtain ⟨c,ran,halt,ans⟩ := runs tape
      obtain ⟨log,trace⟩ := TraceWithin.of_run A.queryAt ran
      exact result (long_trace A L k answerBit word h tape _ log (out tape) ⟨c,trace,halt,ans⟩)
    · refine ⟨fun _ => characteristic L word,fun tape =>
        result (short_trace A L k answerBit word (by omega) tape _),?_⟩
      simp [eventCount]
  · rintro ⟨A,p,t,works⟩
    exact ⟨0,A,p,t,fun w _ => works w⟩

theorem batch_iff : EventuallyBatch L ↔ BPPWithSATBatch L := by
  constructor
  · rintro ⟨k,A,p,t,works⟩
    have allWords (word : List Bool) :
        ∃ (qs : Transcript (p.eval word.length) → List (List Bool))
          (out : (List Bool → Bool) → Transcript (p.eval word.length) → Bool),
          (∀ O tape, Reports (machine A L k) O (beforeInput word tape)
            ((t+C 2).eval word.length) (qs tape) (out O tape)) ∧
          3 * eventCount (Transcript (p.eval word.length)) (fun tape => out answerBit tape ≠ characteristic L word) ≤
            Fintype.card (Transcript (p.eval word.length)) := by
      rw [eval_add,eval_C]
      by_cases h : k ≤ word.length
      · obtain ⟨qs,out,runs,err⟩ := works word h
        exact ⟨qs,out,fun O tape => long_trace A L k O word h tape _ _ _ (runs O tape),err⟩
      · refine ⟨fun _ => [],fun _ _ => characteristic L word,
          fun O tape => short_trace A L k O word (by omega) tape _,?_⟩
        simp [eventCount]
    choose qs out runs err using allWords
    let alg : PolynomialSATBatchDecision := {
      machine := machine A L k
      coins := p
      time := t+C 2
      batch := qs
      output := fun O word => out word O
      runs := fun O word => runs word O }
    exact ⟨alg,err⟩
  · rintro ⟨alg,err⟩
    exact ⟨0,alg.machine,alg.coins,alg.time,fun word _ =>
      ⟨alg.batch word,fun O => alg.output O word,fun O => alg.runs O word,err word⟩⟩

theorem random_reduction (target : List Bool → Prop) (reduction : RandomQuery.RandomReduction L target)
    (algorithm : EventuallyBPPWithSAT target) :
    BPPWithSAT L ∧ ThreeBlockTime.Defines true (characteristic L) ∧ ThreeBlockTime.Defines false (characteristic L) := by
  have closed := RandomQuery.closed L target reduction ((adaptive_iff target).mp algorithm)
  exact ⟨closed,adaptive_containment L closed⟩

end

end NPOracle.BitOracleFinite
