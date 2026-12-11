import Theoretical.Machines.Core.HistoryCompilerClock
import Theoretical.Machines.Core.HistoryReplay
import Theoretical.Machines.BitOracle.NPProgramBatch
import Theoretical.Hierarchy.Toda.TodaSATPorts

namespace NPOracle.BitOracleReplay

open BitOracleTime RankTruncation RawSATBatch TodaExistential.Timed BitQuerySubstitution BitEmit

variable (M : Machine) {c p : Polynomial Nat} (G : Graphs c p)
  (O : List Bool → Prop)

/-- The query generator is defined on every supplied history. Reachability
is only needed when identifying the final output with the machine run. -/
theorem compile_history (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length))) :
    ∃ D : Family c.eval, Clocked D ∧ Valid D ∧ ∀ w t,
      (D w t).q = p.eval w.length ∧
      (∀ k, (D w t).reaches k ↔ RankAtLeast (G w t)
        (fun v => report M (replay M (beforeInput w t) (List.ofFn v)))
        (guarded M O (beforeInput w t) (p.eval w.length)) k) ∧
      ∀ b, Returns M (characteristic O) (beforeInput w t) [b] (p.eval w.length) →
        actual D w t = b := by
  obtain ⟨S,red⟩ := sat_reduction np
  let B := program M G S
  have sem (w t) : (B w t).system CircuitSATGeneratorTM.SAT =
      guarded M O (beforeInput w t) (p.eval w.length) := by
    funext i h
    exact propext (program_query M G S O red w t i h)
  have ok : OracleMachine.RespectsGraph B CircuitSATGeneratorTM.SAT := by
    intro w t
    rw [sem]
    exact valid w t
  obtain ⟨V,width,U,eq⟩ := OracleMachine.uniform (seed c.eval)
    (fun z => B z.1 z.2) sat_in_np (program_clock M G S signs)
  let D : Family c.eval := fun w t => (B w t).compile V (width ⟨w,t⟩)
  have system_eq (w t) : (D w t).system = guarded M O (beforeInput w t) (p.eval w.length) :=
    (eq ⟨w,t⟩).trans (sem w t)
  refine ⟨D,U,?_,fun w t => ⟨rfl,?_,?_⟩⟩
  · intro w t
    rw [Program.Valid,system_eq]
    exact valid w t
  · intro k
    rw [Program.reaches,system_eq]
    rfl
  · rintro b ⟨z,ran,halt,out⟩
    rw [actual,Program.answer,system_eq]
    change report M (replay M (beforeInput w t) (replies M O (beforeInput w t) (p.eval w.length))) = b
    rw [guarded_run M O _ _ z ran halt,report,out]
    rfl

theorem bounded_rank_batch (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (L : List Bool → Prop) (budget : Polynomial Nat)
    (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount _ (fun t => out w t ≠ characteristic L w) ≤
      Fintype.card (Transcript (c.eval w.length)))
    (tail : ∀ w : List Bool, 6 * eventCount (Transcript (c.eval w.length)) (fun t =>
      RankAtLeast (G w t) (fun v => report M (replay M (beforeInput w t) (List.ofFn v)))
        (guarded M O (beforeInput w t) (p.eval w.length)) (budget.eval w.length+1)) ≤
      Fintype.card (Transcript (c.eval w.length))) : InBPPNPBatch L := by
  obtain ⟨D,clock,good,spec⟩ := compile_history M G O np signs valid
  apply RankTruncation.tail_batch c budget D L clock good
  · intro w
    have eq : actual D w = out w := funext fun t => (spec w t).2.2 _ (ran w t)
    rw [eq]
    exact err w
  · intro w
    unfold overflow
    simpa only [fun t => (spec w t).2.1 (budget.eval w.length+1)] using tail w

/-- A full signed graph always works. Replacing it by a tighter graph
requires a separate proof of validity, but no extra semantic oracle. -/
theorem adaptive_representation (L : List Bool → Prop) (h : InBPPNP L) :
    ∃ (c : Polynomial Nat) (D : Family c.eval), Clocked D ∧ Valid D ∧
      ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
        (fun t => actual D w t ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)) := by
  obtain ⟨K,np,B,r,time,works⟩ := h
  let H : Graphs r time := fun _ _ => ⟨fun _ _ => True,fun _ _ => True⟩
  have timed : SignsClock H := by
    intro X s a i j _ _ _
    have yes : Checks s (fun _ => True) := (Tests.fixed s true).check (by simp)
    exact ⟨yes,yes⟩
  have valid (w t) : Respects (H w t) (guarded B K (beforeInput w t) (time.eval w.length)) := by
    intro i x y le
    have eq : x = y := by
      funext j
      exact Bool.eq_iff_iff.mpr ⟨(le j).1 trivial,(le j).2 trivial⟩
    rw [eq]
    exact id
  obtain ⟨D,clock,good,spec⟩ := compile_history B H K np timed valid
  refine ⟨r,D,clock,good,fun w => ?_⟩
  obtain ⟨out,run,rate⟩ := works w
  have eq : actual D w = out := funext fun t => (spec w t).2.2 _ (run t)
  rw [eq]
  exact rate

end NPOracle.BitOracleReplay
