import Theoretical.Hierarchy.Advice.UniformParityMatrix

namespace NPOracle.RawParityWitnessVerifierTM.UniformCheck

open BinaryResidue BitEmit SATQueryCertificate TodaExistential.Timed OracleDecision
  LocalArithmetization BitOracleTime BitOracleCount

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

open AdaptiveSATBlocks

attribute [local irreducible] coins slots degreeBound

private theorem reindex {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (f : Y → Prop) :
    eventCount X (fun x => f (e x)) = eventCount Y f := by
  rw [eventCount_card,eventCount_card]
  exact Nat.card_congr (e.subtypeEquiv (p := fun x => f (e x)) (q := f) (fun _ => Iff.rfl))

private theorem table_bound {I : Type} [Fintype I] (r s : Nat) (k : Nat)
    (bad : I → Transcript s → Prop) (h : ∀ i,
      4 * eventCount (Transcript s) (bad i) ≤ Fintype.card (Transcript s))
    (size : Fintype.card I = 2^r)
    (accepted : Transcript (k*s) → Prop)
    (sub : ∀ t, accepted t → ∃ i, ∀ j : Fin k, bad i (readTable t j)) :
    4^k * eventCount (Transcript (k*s)) accepted ≤ 2^r * Fintype.card (Transcript (k*s)) := by
  let E : Transcript (k*s) ≃ (Fin k → Transcript s) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
  let any := fun u : Fin k → Transcript s => ∃ i, ∀ j, bad i (u j)
  have mono : eventCount (Transcript (k*s)) accepted ≤ eventCount _ any :=
    (eventCount_mono (Q := fun x => any (E x)) sub).trans_eq (reindex E any)
  refine (Nat.mul_le_mul_left _ mono).trans ((repeated_union 4 k bad h).trans_eq ?_)
  rw [size,Fintype.card_congr E]
  simp only [Transcript,Fintype.card_fun,Fintype.card_fin]

private theorem cancel (d n e c : Nat) (h : 4^(d+n+2) * e ≤ 2^d * c) :
    2^(d + 2*n + 4) * e ≤ c := by
  have eq : 4^(d+n+2) = 2^d * 2^(d+2*n+4) := by
    rw [show 4 = 2^2 by decide, ← pow_mul,← pow_add]
    congr 1
    omega
  rw [eq,mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by positivity)

/-- The first block, including the entire advice, may be chosen after
the tape is known. A union over advice suffices, regardless of the
number of different certificates for any one answer. -/
theorem matrix_error (P : AdviceTable) (m : Nat) (w : List Bool) (b : Bool)
    (wrong : b ≠ wordCircuitParity w) :
    2^(P.length m + 2*w.length + 4) * eventCount (Transcript (publicBits P m w.length))
      (Accepted P m w b) ≤ Fintype.card (Transcript (publicBits P m w.length)) := by
  let bad := fun (a : P.RowsAt m) (t : Transcript (coins w.length)) =>
    NoConflictingAnswers (P.check m a) ∧ (∃ y, P.check m a w b y = true) ∧ Pass P m a w b t
  have rate (a : P.RowsAt m) : 4 * eventCount _ (bad a) ≤ Fintype.card (Transcript (coins w.length)) := by
    by_cases ok : NoConflictingAnswers (P.check m a) ∧ (∃ y, P.check m a w b y = true)
    · exact (Nat.mul_le_mul_left _ (eventCount_mono (fun _ h => h.2.2))).trans
        (false_accepts ok.1 ok.2 wrong)
    · have impossible (t) : ¬bad a t := fun h => ok ⟨h.1,h.2.1⟩
      simp [eventCount,impossible]
  apply cancel
  refine table_bound (P.length m) (coins w.length) (copies P m w.length) bad rate
    (by simp [AdviceTable.RowsAt,Transcript]) _ ?_
  intro t h
  obtain ⟨a,strong,first,paths⟩ := (accepted_iff P m w b t).mp h
  exact ⟨a,fun j => ⟨strong,first,paths j⟩⟩

end NPOracle.RawParityWitnessVerifierTM.UniformCheck
