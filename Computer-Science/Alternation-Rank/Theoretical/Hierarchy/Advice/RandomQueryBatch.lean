import Theoretical.Machines.BitOracle.BitOracleBatchAmplification
import Theoretical.Machines.BitOracle.BitOracleFinite

namespace NPOracle.RandomQuery

open Turing StateTransition Polynomial SATQueryCertificate RawSATBatch

noncomputable section

variable (G : Generator) (p q : Polynomial Nat)

open BitOracleTime BitOracleRepeat BinaryResidue

/-- The outer reduction uses no oracle and the batch depends only on
the chosen query and the usable inner coin prefix. The same batch works
for every possible assignment of replies. -/
theorem batch_closed (source target : List Bool → Prop) (reduction : RandomReduction source target)
    (algorithm : BPPWithSATBatch target) : BPPWithSATBatch source := by
  obtain ⟨F,u,outer⟩ := reduction
  obtain ⟨A,correct⟩ := algorithm
  obtain ⟨B,_,_,_,error⟩ := batch_amplify A target correct (C 24) (by intro n; rw [eval_C]; decide)
  let M := composed F u B.coins B.machine
  let time := total F u B.coins B.time
  let coins := u + reserve F u B.coins
  have perWord (word : List Bool) :
      ∃ (log : Transcript (coins.eval word.length) → List (List Bool))
        (out : (List Bool → Bool) → Transcript (coins.eval word.length) → Bool),
        (∀ O tape, Reports M O (beforeInput word tape) (time.eval word.length) (log tape) (out O tape)) ∧
        8 * eventCount (Transcript (coins.eval word.length)) (fun t => out answerBit t ≠ characteristic source word) ≤
          3 * Fintype.card (Transcript (coins.eval word.length)) := by
    unfold coins; rw [eval_add]
    let a := u.eval word.length
    let b := (reserve F u B.coins).eval word.length
    let e := Fin.appendEquiv (α := Bool) a b
    let query := fun tape : Transcript a => F.generate (beforeInput word tape)
    let truth := fun tape => characteristic target (query tape)
    let log := fun (tape : Transcript a) (fresh : Transcript b) =>
      B.batch (query tape) (padCoinPrefix (enough F u B.coins word tape) fresh)
    let vote := fun O (tape : Transcript a) (fresh : Transcript b) =>
      B.output O (query tape) (padCoinPrefix (enough F u B.coins word tape) fresh)
    refine ⟨fun x => log (e.symm x).1 (e.symm x).2,fun O x => vote O (e.symm x).1 (e.symm x).2,?_,?_⟩
    · intro O packed
      obtain ⟨⟨tape,fresh⟩,rfl⟩ := e.surjective packed
      simp only [Equiv.symm_apply_apply]
      exact joint_trace F u B.coins B.machine O B.time word tape fresh _ (B.runs O (query tape) _)
    · apply packed_bound truth (vote answerBit) _ (outer word)
      intro tape
      have h := error (query tape)
      rw [eval_C] at h
      exact prefix_bound (enough F u B.coins word tape) _ 24 h
  choose log out runs err using perWord
  let alg : PolynomialSATBatchDecision := {
    machine := M
    coins := coins
    time := time
    batch := log
    output := fun O word => out word O
    runs := fun O word => runs word O }
  exact batch_restore alg source err

theorem eventual_batch (source target : List Bool → Prop) (reduction : RandomReduction source target)
    (algorithm : BitOracleFinite.EventuallyBatch target) : BPPWithSATBatch source :=
  batch_closed source target reduction ((BitOracleFinite.batch_iff target).mp algorithm)

end

end NPOracle.RandomQuery
