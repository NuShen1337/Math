import Theoretical.Hierarchy.Advice.RandomQuery
import Theoretical.Hierarchy.Advice.RandomQueryError
import Theoretical.Hierarchy.Advice.AdaptiveSATContainment

namespace NPOracle.RandomQuery

open Turing StateTransition Polynomial SATQueryCertificate RawSATBatch

noncomputable section

variable (G : Generator) (p q : Polynomial Nat)

open BitOracleTime BitOracleRepeat BitOracleReplay BinaryResidue

theorem joint_trace (M : Machine) (O : List Bool → Bool) (t : Polynomial Nat)
    (word : List Bool) (tape : Transcript (p.eval word.length)) (fresh : Transcript ((reserve G p q).eval word.length))
    (b : Bool) {log : List (List Bool)}
    (back : Reports M O (beforeInput (G.generate (beforeInput word tape))
        (padCoinPrefix (enough G p q word tape) fresh))
      (t.eval (G.generate (beforeInput word tape)).length) log b) :
    Reports (composed G p q M) O (beforeInput word (Fin.append tape fresh))
      ((total G p q t).eval word.length) log b := by
  obtain ⟨rest,split⟩ := split_reserved (enough G p q word tape) fresh
  have size := congrArg List.length split.symm
  rw [List.length_ofFn (f := fresh)] at size
  have run := compose_trace G p q M O t word tape _ rest List.length_ofFn size b back
  rw [← split] at run
  simpa only [beforeInput,frame,List.ofFn_fin_append,List.append_assoc] using run

theorem packed_bound {a b : Nat} (truth : Transcript a → Bool)
    (vote : Transcript a → Transcript b → Bool) (result : Bool)
    (outer : 3 * eventCount (Transcript a) (fun t => truth t ≠ result) ≤ Fintype.card (Transcript a))
    (inner : ∀ t, 24 * eventCount (Transcript b) (fun fresh => vote t fresh ≠ truth t) ≤ Fintype.card (Transcript b)) :
    let e := Fin.appendEquiv (α := Bool) a b
    8 * eventCount (Transcript (a+b)) (fun x => vote (e.symm x).1 (e.symm x).2 ≠ result) ≤
      3 * Fintype.card (Transcript (a+b)) := by
  let e := Fin.appendEquiv (α := Bool) a b
  let bad := fun pair : Transcript a × Transcript b => vote pair.1 pair.2 ≠ result
  have same : eventCount _ (fun x => bad (e.symm x)) = eventCount _ bad := by
    rw [eventCount_card,eventCount_card,Nat.card_congr (e.symm.subtypeEquivOfSubtype (p := bad))]
  change 8 * eventCount _ (fun x => bad (e.symm x)) ≤ 3 * Fintype.card (Transcript (a+b))
  rw [same,← Fintype.card_congr e]
  exact joint_error truth vote result outer inner

/-- A randomized many-one reduction can select queries of different
lengths on different outer tapes. The machine reserves enough inner bits
for the longest query, but the simulation reads only the required prefix. -/
theorem closed (source target : List Bool → Prop) (reduction : RandomReduction source target)
    (algorithm : BPPWithSAT target) : BPPWithSAT source := by
  obtain ⟨G,p,outer⟩ := reduction
  obtain ⟨M,q,t,inner⟩ := amplify target algorithm (C 24) (by intro n; rw [eval_C]; decide)
  choose output runs error using inner
  apply restore_third
  refine ⟨composed G p q M,p + reserve G p q,total G p q t,fun word => ?_⟩
  rw [eval_add]
  let a := p.eval word.length
  let b := (reserve G p q).eval word.length
  let e := Fin.appendEquiv (α := Bool) a b
  let query := fun tape : Transcript a => G.generate (beforeInput word tape)
  let truth := fun tape => characteristic target (query tape)
  let vote := fun (tape : Transcript a) (fresh : Transcript b) =>
    output (query tape) (padCoinPrefix (enough G p q word tape) fresh)
  refine ⟨fun packed => vote (e.symm packed).1 (e.symm packed).2,?_,?_⟩
  · intro packed
    obtain ⟨⟨tape,fresh⟩,rfl⟩ := e.surjective packed
    simp only [Equiv.symm_apply_apply]
    obtain ⟨c,ran,halt,value⟩ := runs (query tape) (padCoinPrefix (enough G p q word tape) fresh)
    obtain ⟨log,trace⟩ := TraceWithin.of_run M.queryAt ran
    obtain ⟨d,full,stop,result⟩ := joint_trace G p q M answerBit t word tape fresh
      (vote tape fresh) (log := log) ⟨c,trace,halt,value⟩
    exact ⟨d,full.to_run,stop,result⟩
  · have innerBound (tape : Transcript a) :
        24 * eventCount (Transcript b) (fun fresh => vote tape fresh ≠ truth tape) ≤ Fintype.card (Transcript b) := by
      have h := error (query tape)
      rw [eval_C] at h
      exact prefix_bound (enough G p q word tape) _ 24 h
    exact packed_bound truth vote _ (outer word) innerBound

theorem three_block (source target : List Bool → Prop) (reduction : RandomReduction source target)
    (algorithm : BPPWithSAT target) :
    ThreeBlockTime.Defines true (characteristic source) ∧ ThreeBlockTime.Defines false (characteristic source) :=
  adaptive_containment _ (closed source target reduction algorithm)

end

end NPOracle.RandomQuery
