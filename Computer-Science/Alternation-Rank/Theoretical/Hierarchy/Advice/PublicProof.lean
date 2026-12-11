import Theoretical.Hierarchy.Advice.PublicProofClock
import Theoretical.Hierarchy.Advice.ShiftBatch
import Theoretical.Hierarchy.Advice.UniformTwoPadded
import Theoretical.Hierarchy.Toda.TodaRestartCollapse

namespace NPOracle.TodaExistential.Timed

open BitEmit BitOracleTime SATQueryCertificate RawSATBatch AdaptiveSATBlocks

namespace ShiftBatch

variable (P : AdviceTable) (B : ShiftBatch)

variable {P B} {L O : List Bool → Prop}

/-- In both directions, the public proof relation is used on the
universal side. No certificate selection function is needed. -/
theorem eliminate (clock : B.Clocked) (red : B.Both O L)
    (ok : P.Correct O) (all : Covering P O) (b : Bool) :
    InSigmaTwo (fun w => b = characteristic L w) := by
  obtain ⟨p,hp⟩ := permitted_bound clock
  have m := (Writes.input (id : List Bool → List Bool)).length.eval p
  have a := (m.add (Counts.constant _ 1)).mul (m.eval P.advice)
  have k := clock.2.2.1
  exact UniformTwo.padded (p := firstBits P B p.eval) (q := lastBits P B p.eval)
    (clock.1.add a) (clock.2.1.add (k.add (k.mul (m.eval P.proofSize))))
    (simulate P B p.eval b) (fun _ u v hw => simulate_writer P clock p b u v hw)
    (fun w => simulated red hp ok all w b)

theorem two_sides (clock : B.Clocked) (red : B.Both O L)
    (ok : P.Correct O) (all : Covering P O) : InSigmaTwo L ∧ InPiTwo L := by
  have yes := eliminate clock red ok all true
  have no := eliminate clock red ok all false
  have left : (fun w => true = characteristic L w) = L := by
    funext w
    simp [characteristic]
  have right : (fun w => false = characteristic L w) = fun w => ¬L w := by
    funext w
    simp [characteristic]
  rw [left] at yes
  rw [right] at no
  exact ⟨yes,no⟩

open BitOracleCount PrefixSearch

theorem ph_two (ok : P.Correct parityLanguage) (all : Covering P parityLanguage)
    (hl : InPH L) : InSigmaTwo L ∧ InPiTwo L := by
  obtain ⟨_,clock,red⟩ := of_ph hl
  exact two_sides clock red ok all

theorem restart (h : InBPPNPBatch parityLanguage)
    (ok : P.Correct parityLanguage) (all : Covering P parityLanguage) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo ∧ InPiTwo = RestartSAT ∧
    RestartSAT = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP :=
  second_restart h (fun _ hl => (ph_two ok all hl).1)

end ShiftBatch

end NPOracle.TodaExistential.Timed
