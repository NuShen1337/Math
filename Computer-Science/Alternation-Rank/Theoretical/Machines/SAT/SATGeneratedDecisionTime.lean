import Theoretical.Machines.SAT.SATGeneratedDecisionTM
import Theoretical.Rank.NondeterministicTimeModel

namespace NPOracle.SATGeneratedDecisionTM

open Turing StateTransition SATQueryCertificate

noncomputable section

@[instance_reducible] private def solverAlphabets (k : SATExhaustiveTM.Stack) : Fintype (SATExhaustiveTM.Alphabet k) := by
  cases k with
  | checker k =>
    cases k with
    | prepare j => cases j <;> infer_instance
    | evaluate j =>
      cases j with
      | compiler s => cases s <;> infer_instance
      | _ => infer_instance
  | _ => infer_instance

private def verdict {G : Generator} : Register G → Bool
  | .inr (.control (some true)) => true
  | _ => false

def deterministic (G : Generator) (work : ∀ k : G.machine.K, Fintype (G.machine.Γ k)) :
    NondeterministicTime.Machine where
  base := machine G
  workAlphabets := fun
    | .inl k => work k
    | .inr k => solverAlphabets k
  inputAlphabet := Equiv.cast G.inputBool
  Choice := Unit
  choiceFinite := inferInstance
  instructions := fun _ => instructions G
  accept := verdict

private theorem cast_input {A : Type} (e : A = Bool) (xs : List Bool) :
    xs.map (Equiv.cast e).symm = cast (congrArg List e.symm) xs := by
  subst A
  simp

private theorem same_start (G : Generator) (work : ∀ k : G.machine.K, Fintype (G.machine.Γ k)) (bits : List Bool) :
    (deterministic G work).start bits = initList (machine G) (inputBits G bits) :=
  congrArg (initList (machine G)) (cast_input G.inputBool bits)

theorem trace_of_iterated {X : Type} (f : X → Option X) (n : Nat) {a b : X}
    (h : (flip bind f)^[n] (some a) = some b) :
    NondeterministicTime.Run (fun _ : Unit => f) a n b := by
  induction n generalizing a with
  | zero =>
    change some a = some b at h
    obtain rfl := Option.some.inj h
    exact .refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind f)^[n] (f a) = some b at h
    cases move : f a with
    | none =>
      have stuck : (flip bind f)^[n] (none : Option X) = none :=
        Function.iterate_fixed (f := flip bind f) (x := none) rfl n
      rw [move,stuck] at h
      cases h
    | some c =>
      rw [move] at h
      exact .step () move (ih h)

theorem iterated_of_trace {X : Type} {f : X → Option X} {a b : X} {n : Nat}
    (run : NondeterministicTime.Run (fun _ : Unit => f) a n b) :
    (flip bind f)^[n] (some a) = some b := by
  induction run with
  | refl x => rfl
  | step choice move rest ih =>
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[_] (f _) = some _
    rw [move]
    exact ih

private theorem stops (G : Generator) (c : Cfg G) (halt : c.l = none) : (machine G).step c = none := by
  obtain ⟨l,r,s⟩ := c
  cases l with | none => rfl | some l => cases halt

/-- For a fixed certified interpreter with finite work alphabets, the
language of input frames whose generated SAT query is satisfiable is
decided by the composed machine with a single-exponential bound. -/
theorem generated_in_nexp (G : Generator) (work : ∀ k : G.machine.K, Fintype (G.machine.Γ k)) :
    NondeterministicTime.NEXP₂ (fun input => CircuitSATGeneratorTM.SAT (G.generate input)) := by
  refine ⟨exponent G,deterministic G work,fun input => ?_⟩
  obtain ⟨c,⟨run⟩,halt,state,_⟩ := run_generated_exponential G input
  have value : verdict c.var = decideWord (G.generate input) := by
    rw [state]
    cases decideWord (G.generate input) <;> rfl
  constructor
  · intro yes
    have trace := trace_of_iterated (machine G).step run.steps run.evals_in_steps
    have accepted := (decides_sat (G.generate input)).mpr yes
    have path : NondeterministicTime.Run (deterministic G work).step ((deterministic G work).start input) run.steps c := by
      rw [same_start G work input]
      exact trace
    exact ⟨c,run.steps,path,run.steps_le_m,halt,value.trans accepted⟩
  · rintro ⟨d,steps,trace,_,stop,accepted⟩
    have path : NondeterministicTime.Run (fun _ : Unit => (machine G).step)
        (initList (machine G) (inputBits G input)) steps d := by
      rw [← same_start G work input]
      exact trace
    have reached : d ∈ StateTransition.eval (machine G).step (initList (machine G) (inputBits G input)) :=
      mem_eval.mpr ⟨reaches_of_evalsTo _ ⟨steps,iterated_of_trace path⟩,stops G d stop⟩
    have decided : c ∈ StateTransition.eval (machine G).step (initList (machine G) (inputBits G input)) :=
      mem_eval.mpr ⟨reaches_of_evalsTo _ run.toEvalsTo,stops G c halt⟩
    have equal := Part.mem_unique reached decided
    change verdict d.var = true at accepted
    rw [equal,value] at accepted
    exact (decides_sat (G.generate input)).mp accepted

end

end NPOracle.SATGeneratedDecisionTM
