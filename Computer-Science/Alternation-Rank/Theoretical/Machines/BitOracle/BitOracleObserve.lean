import Theoretical.Machines.BitOracle.BitOracleFiniteTrace
import Theoretical.Machines.BitOracle.BitOraclePrecomposeTrace
import Theoretical.Machines.BitOracle.BitQuerySubstitutionModel
import Theoretical.Machines.SAT.RawSATBatchTimedReply

namespace NPOracle.BitQuerySubstitution

open Turing StateTransition RawSATBatch BitOracleTime BitOracleReplay SATQueryCertificate
open BitMachineCompose (init_at init_else)
open BitOracleFinite (image bank core_step)

variable {M : Machine} {O : List Bool → Bool} {u v z : List Bool} {p q : Nat}

theorem Returns.weaken (h : Returns M O u v p) (le : p ≤ q) : Returns M O u v q := by
  obtain ⟨c,⟨run⟩,halt,out⟩ := h
  exact ⟨c,⟨⟨run.toEvalsTo,run.steps_le_m.trans le⟩⟩,halt,out⟩

noncomputable def front (g : Generator) (A : Machine) :=
  let G := timedGenerator g
  BitOraclePrecompose.machine G.tm G.inputAlphabet G.outputAlphabet A

theorem Returns.front (h : Returns M O v z p) (g : Generator) (gen : g.generate u = v) :
    Returns (BitQuerySubstitution.front g M) O u z (g.clock.eval u.length + p + 2*v.length + 4) := by
  obtain ⟨d,run,halt,out⟩ := h
  let A := timedGenerator g
  obtain ⟨log,trace⟩ := TraceWithin.of_run M.queryAt run
  have first : TM2OutputsInTime A.tm (u.map A.inputAlphabet.symm)
      (some (v.map A.outputAlphabet.symm)) (g.clock.eval u.length) := by
    rw [← gen]
    exact A.outputsFun _
  have full := BitOraclePrecompose.precompose_trace (A := A.tm) (B := M) (oracle := O)
    (input := A.inputAlphabet) (output := A.outputAlphabet) _ v d halt _ _ log first trace
  exact ⟨_,full.to_run,rfl,(congrArg (fun t => t.map M.outputAlphabet)
    (BitOraclePrecompose.second_stack d M.base.k₁)).trans out⟩

variable (A : Machine) (f : Option Bool → Bool)

private def finish : BitOracleFinite.Label A → BitOracleFinite.Code A
  | .inr l => StackPhaseLink.code (BitOracleFinite.phase A) (A.base.m l)
  | .inl _ => .peek (some A.base.k₁) (fun r b => (r.1,f (b.map A.outputAlphabet)))
      (.push none Prod.snd .halt)

/-- Read the output stack, distinguishing no output from a false bit.
The added transition never calls the oracle. -/
noncomputable def observe : Machine :=
  let B := BitOracleFinite.machine A (fun _ => False) 0
  { B with base := { B.base with main := .inr A.base.main, m := finish A f } }

private theorem lift (c d : A.base.Cfg) (h : A.step O c = some d) :
    (observe A f).step O (image A c) = some (image A d) := by
  obtain ⟨l,v,w⟩ := c
  cases l with
  | none => cases h
  | some l => exact core_step A (fun _ => False) 0 O ⟨some l,v,w⟩ d h

private theorem start (input : List Bool) :
    initial (observe A f) input = image A (initial A input) := by
  refine congrArg (TM2.Cfg.mk _ (A.base.initialState,false)) ?_
  funext k
  change BitOracleFinite.Stack A at k
  cases k with
  | none => rfl
  | some k =>
    by_cases h : k = A.base.k₀
    · subst k
      exact (init_at (observe A f).base _).trans (init_at A.base _).symm
    · have ne : some k ≠ (observe A f).base.k₀ := fun eq => h (Option.some.inj eq)
      exact (init_else (observe A f).base _ ne).trans (init_else A.base _ h).symm

theorem Returns.observe (h : Returns M O u z p) (g : Option Bool → Bool) :
    Returns (BitQuerySubstitution.observe M g) O u [g z.head?] (p+1) := by
  obtain ⟨⟨l,v,w⟩,ran,halt,out⟩ := h
  change l = none at halt
  subst l
  obtain ⟨pre⟩ := map_timed_run _ (lift M g (O := O)) ran
  rw [← start M g] at pre
  let d := TM2.stepAux (finish M g (.inl true)) (v,false) (bank M w)
  have step : (BitQuerySubstitution.observe M g).step O (image M ⟨none,v,w⟩) = some d := rfl
  rw [Nat.add_comm p]
  refine ⟨d,⟨EvalsToInTime.trans _ p 1 _ _ _ pre ⟨⟨1,step⟩,le_rfl⟩⟩,rfl,?_⟩
  change List.map id (d.stk none) = _
  change (w M.base.k₁).map M.outputAlphabet = z at out
  rw [← out]
  simp [d,finish,TM2.stepAux,bank]

end NPOracle.BitQuerySubstitution
