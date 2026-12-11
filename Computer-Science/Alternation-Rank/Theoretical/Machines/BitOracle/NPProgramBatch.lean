import Theoretical.Machines.BitOracle.NPProgramBridge
import Theoretical.Rank.RankBatchExact
import Theoretical.Rank.RankBatchTail

namespace NPOracle.RankTruncation.OracleMachine

open BitEmit AdaptiveSATBlocks TodaExistential.Timed BitOracleTime Polynomial RawSATBatch BatchAdvice

theorem threshold {A : Type} {s : A → List Bool} {M : A → OracleMachine}
    {O : List Bool → Prop} (np : InNP O) (clock : Timed s M)
    (valid : ∀ a, Respects (M a).graph ((M a).system O)) {r : A → Nat} (hr : Counts s r) :
    ∃ L, InNP L ∧ ∀ a, L (s a) ↔ (M a).reaches O (r a) := by
  obtain ⟨S,width,U,eq⟩ := uniform s M np clock
  have v : ∀ a, ((M a).compile S (width a)).Valid := by
    intro a
    rw [Program.Valid,eq]
    exact valid a
  obtain ⟨L,hL,h⟩ := U.threshold hr v
  refine ⟨L,hL,fun a => ?_⟩
  rw [h,Program.reaches,eq]
  rfl

variable (c p : Polynomial Nat) (M : Inputs c.eval) {O : List Bool → Prop}
  (np : InNP O) (clock : Clock M) (valid : RespectsGraph M O)

include np clock valid

theorem realization :
    ∃ D : Family c.eval, Clocked D ∧ Valid D ∧
      (∀ w t, actual D w t = (M w t).answer O) ∧
      ∀ w t, (D w t).reaches = (M w t).reaches O := by
  obtain ⟨S,width,U,eq⟩ := uniform (seed c.eval) (fun z => M z.1 z.2) np clock
  refine ⟨fun w t => (M w t).compile S (width ⟨w,t⟩), U, ?_, ?_, ?_⟩
  · intro w t
    rw [Program.Valid,eq ⟨w,t⟩]
    exact valid w t
  · intro w t
    unfold actual Program.answer
    rw [eq ⟨w,t⟩]
    rfl
  · intro w t
    funext k
    rw [Program.reaches,eq ⟨w,t⟩]
    rfl

theorem exact_batch (bound : ∀ w t, ¬(M w t).reaches O (p.eval w.length+1)) :
    ∃ L, InNP L ∧ ∃ A : PolynomialSATBatchDecision,
      (∀ n, A.coins.eval n = c.eval n) ∧ ∀ w : List Bool,
      ∃ e : Transcript (A.coins.eval w.length) ≃ Transcript (c.eval w.length),
      ∀ t, (A.batch w t).length = p.eval w.length ∧
        A.output (characteristic L) w t = (M w (e t)).answer O := by
  obtain ⟨D,U,V,out,r⟩ := realization c M np clock valid
  obtain ⟨L,hL,A,coins,run⟩ := RankTruncation.exact_batch c p D U V (by
    intro w t
    rw [overflow,r]
    exact bound w t)
  exact ⟨L,hL,A,coins,by simpa only [out] using run⟩

theorem tail_batch (L : List Bool → Prop)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => (M w t).answer O ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (tail : ∀ w : List Bool, 6 * eventCount (Transcript (c.eval w.length))
      (fun t => (M w t).reaches O (p.eval w.length+1)) ≤ Fintype.card (Transcript (c.eval w.length))) :
    InBPPNPBatch L := by
  obtain ⟨D,U,V,out,r⟩ := realization c M np clock valid
  apply RankTruncation.tail_batch c p D L U V
  · simpa only [out] using err
  · simpa only [show overflow D p.eval = fun w t => (M w t).reaches O (p.eval w.length+1) from
      funext fun w => funext fun t => congrFun (r w t) _] using tail

end NPOracle.RankTruncation.OracleMachine
