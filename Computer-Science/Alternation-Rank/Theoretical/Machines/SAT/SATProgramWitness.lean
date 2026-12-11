import Theoretical.Machines.SAT.SATProgramWitnessModel
import Theoretical.Machines.SAT.SATProgramRankChecker
import Theoretical.Rank.ActualRankEncoding

namespace NPOracle.SATQueryCertificate.ProgramRank

open ThresholdEncoding

private theorem shape_respects (I : Instance) :
    ActualRankEncoding.respectsBit (witnessShape I) = true := by
  apply (ActualRankEncoding.respectsBit_correct _).mpr
  intro i p q _ _
  simp [witnessShape,ActualRankEncoding.Instance.system]

private theorem shape_certified (I : Instance) (v : Transcript I.queries) :
    ActualRankEncoding.certifiedBit (witnessShape I) v = true := by
  apply (ActualRankEncoding.certifiedBit_correct _ _).mpr
  simp [Certified,CertifiedBefore,witnessShape,ActualRankEncoding.Instance.system]

private theorem shape_check (G : Generator) (I : Instance) (witness : List Bool) :
    checkWitness I.threshold I.signs I.outputCircuit.eval (certifiedBit G I) witness = true ↔
      ActualRankEncoding.checkInstance (witnessShape I) witness = true ∧ certifyRows G I witness := by
  simp only [ActualRankEncoding.checkInstance,shape_respects,ite_true]
  show checkWitness I.threshold I.signs I.outputCircuit.eval (certifiedBit G I) witness = true ↔
    checkWitness I.threshold I.signs I.outputCircuit.eval (ActualRankEncoding.certifiedBit (witnessShape I)) witness = true ∧ _
  unfold checkWitness
  split
  · simp only [CertificateVerifier.check,Bool.and_eq_true,List.all_eq_true,
      List.mem_finRange,true_implies,shape_certified,true_and,certifiedBit_correct,certifyRows]
    constructor
    · rintro ⟨⟨zero,alternates⟩,all⟩
      exact ⟨⟨⟨zero,alternates⟩,fun a => (all a).2⟩,fun a => (all a).1⟩
    · rintro ⟨⟨⟨zero,alternates⟩,all⟩,legal⟩
      exact ⟨⟨zero,alternates⟩,fun a => ⟨legal a,all a⟩⟩
  · simp

/-- The witness shape and all actual SAT certifications together give
exactly the original Boolean check. Signed monotonicity remains a
separate requirement on the original interpreted system. -/
theorem checkInstance_split (G : Generator) (I : Instance) (witness : List Bool) :
    checkInstance G I witness = true ↔ Respects I.signs.graph (system G I) ∧
      ActualRankEncoding.checkInstance (witnessShape I) witness = true ∧ certifyRows G I witness := by
  unfold checkInstance
  cases verdict : respectsBit G I with
  | true => simpa [(respectsBit_correct G I).mp verdict] using shape_check G I witness
  | false =>
    have bad : ¬Respects I.signs.graph (system G I) := fun good => by
      have yes := (respectsBit_correct G I).mpr good
      rw [verdict] at yes
      cases yes
    simp [bad]

@[simp] theorem true_circuit_wire (n : Nat) :
    ActualRankEncoding.encodeCircuit (BooleanCircuit.constant n true) =
      [true,false] ++ unary n ++ [false,false,true] := by
  simp [ActualRankEncoding.encodeCircuit,ActualRankEncoding.encodeFields,BooleanCircuit.constant,
    BooleanCircuit.ofFormula,encodeFormula,unary,List.finRange_succ]

end NPOracle.SATQueryCertificate.ProgramRank
