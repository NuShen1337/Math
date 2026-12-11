import Theoretical.Machines.SAT.SATGeneratedDecisionTMModel
import Theoretical.Machines.SAT.SATExhaustiveTime
import Theoretical.Machines.SAT.SATQueryCertificate
import Theoretical.Machines.Core.StackRunSize

namespace NPOracle.SATGeneratedDecisionTM

open Turing StateTransition SATQueryCertificate

noncomputable section

private abbrev step (G : Generator) : Cfg G → Option (Cfg G) := TM2.step (instructions G)
private abbrev RunsIn (G : Generator) (a b : Cfg G) (n : Nat) : Prop := Nonempty (EvalsToInTime (step G) a (some b) n)

private theorem one (G : Generator) {a b : Cfg G} (h : step G a = some b) : RunsIn G a b 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩
private theorem follow (G : Generator) {a b c : Cfg G} {m n : Nat} (h : RunsIn G a b m) (g : RunsIn G b c n) :
    RunsIn G a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (step G) m n a b (some c) h g⟩

private theorem generate_injective (G : Generator) : Function.Injective (generatePhase G).slot := by
  intro x y h
  cases h
  rfl
private def reverseSlot (G : Generator) : Stack G → Option SATExhaustiveTM.Stack
  | .inl k => if k = G.machine.k₁ then some (.archive false) else none
  | .inr k => some k
private theorem decide_injective (G : Generator) : Function.Injective (decisionPhase G).slot := by
  intro x y h
  have recover (k : SATExhaustiveTM.Stack) : reverseSlot G ((decisionPhase G).slot k) = some k := by
    cases k with
    | archive b => cases b <;> simp [reverseSlot,decisionPhase,decisionSlot]
    | _ => rfl
  exact Option.some.inj ((recover x).symm.trans ((congrArg (reverseSlot G) h).trans (recover y)))

private def blank (G : Generator) : Tapes G := fun _ => []

private theorem init_here (M : FinTM2) (w : List (M.Γ M.k₀)) : (initList M w).stk M.k₀ = w := by simp [initList]
private theorem init_else (M : FinTM2) (w : List (M.Γ M.k₀)) (k : M.K) (h : k ≠ M.k₀) :
    (initList M w).stk k = [] := by simp [initList,h]
private theorem halt_here (M : FinTM2) (w : List (M.Γ M.k₁)) : (haltList M w).stk M.k₁ = w := by simp [haltList]

private theorem initial (G : Generator) (input : List Bool) :
    StackPhaseLink.image (generatePhase G) (blank G) (initList G.machine (inputBits G input)) =
      initList (machine G) (inputBits G input) := by
  let raw : List (G.machine.Γ G.machine.k₀) := inputBits G input
  have tapes := StackPhaseLink.place_agrees (generatePhase G) (generate_injective G) (blank G)
    (initList (machine G) raw).stk (initList G.machine raw).stk (fun k => by
      by_cases h : k = G.machine.k₀
      · subst k
        change (initList (machine G) raw).stk (machine G).k₀ = (initList G.machine raw).stk G.machine.k₀
        exact (init_here (machine G) raw).trans (init_here G.machine raw).symm
      · change (initList (machine G) raw).stk (.inl k) = (initList G.machine raw).stk k
        exact (init_else (machine G) raw _ (by intro equal; exact h (Sum.inl.inj equal))).trans
          (init_else G.machine raw _ h).symm)
    (fun s outside => by
      cases s with
      | inl k => exact False.elim (outside ⟨k,rfl⟩)
      | inr k => exact init_else (machine G) raw _ (by intro h; cases h))
  unfold StackPhaseLink.image
  rw [tapes]
  rfl

private def outBits (G : Generator) (word : List Bool) : List (G.machine.Γ G.machine.k₁) :=
  cast (congrArg List G.outputBool.symm) word

private def held (G : Generator) (word : List Bool) : Tapes G :=
  StackPhaseLink.place (generatePhase G) (blank G) (haltList G.machine (outBits G word)).stk

private theorem cast_nil {A B : Type} (h : A = B) : cast (congrArg List h) ([] : List A) = [] := by
  cases h
  rfl

private theorem start_decision (G : Generator) (word : List Bool) :
    step G (StackPhaseLink.image (generatePhase G) (blank G) (haltList G.machine (outBits G word))) =
      some (StackPhaseLink.image (decisionPhase G) (held G word) (initList SATExhaustiveTM.machine word)) := by
  have fallback (k : SATExhaustiveTM.Stack) (different : k ≠ .archive false)
      (separate : decisionSlot G k = .inr k) :
      held G word ((decisionPhase G).slot k) =
        StackPhaseLink.encodeTape (decisionPhase G) k ((initList SATExhaustiveTM.machine word).stk k) := by
    have empty : held G word ((decisionPhase G).slot k) = [] := StackPhaseLink.place_other (generatePhase G) _ _ _
      (by change ¬ ∃ i, Sum.inl i = decisionSlot G k; rw [separate]; rintro ⟨i,e⟩; cases e)
    have read := init_else SATExhaustiveTM.machine word k different
    have encoded := (congrArg (StackPhaseLink.encodeTape (decisionPhase G) k) read).trans
      (cast_nil ((decisionPhase G).alphabet k))
    exact empty.trans encoded.symm
  have tapes := StackPhaseLink.place_agrees (decisionPhase G) (decide_injective G) (held G word) (held G word)
    (initList SATExhaustiveTM.machine word).stk (fun k => by
      by_cases source : k = .archive false
      · subst k
        have h : held G word (.inl G.machine.k₁) = outBits G word :=
          (StackPhaseLink.place_here (generatePhase G) (generate_injective G) _ _ G.machine.k₁).trans
            (halt_here G.machine (outBits G word))
        change held G word (.inl G.machine.k₁) =
          StackPhaseLink.encodeTape (decisionPhase G) (.archive false) ((initList SATExhaustiveTM.machine word).stk
            SATExhaustiveTM.machine.k₀)
        exact h.trans (congrArg (StackPhaseLink.encodeTape (decisionPhase G) (.archive false))
          (init_here SATExhaustiveTM.machine word)).symm
      · exact fallback k source (by
          cases k with
          | archive b => cases b with | false => exact False.elim (source rfl) | true => rfl
          | _ => rfl)) (fun _ _ => rfl)
  unfold StackPhaseLink.image
  rw [tapes]
  rfl

private def complete (G : Generator) (word : List Bool) (c : SATExhaustiveTM.Cfg) (out : Bool) : Cfg G :=
  ⟨none,.inr (.control (some out)),StackPhaseLink.place (decisionPhase G) (held G word) c.stk⟩

private theorem finish_decision (G : Generator) (word : List Bool) (c : SATExhaustiveTM.Cfg) (out : Bool)
    (halt : c.l = none) (answer : c.stk .answer = [out]) :
    step G (StackPhaseLink.image (decisionPhase G) (held G word) c) = some (complete G word c out) := by
  let tapes := StackPhaseLink.place (decisionPhase G) (held G word) c.stk
  have result : tapes (.inr .answer) = [out] :=
    (StackPhaseLink.place_here (decisionPhase G) (decide_injective G) _ _ .answer).trans answer
  unfold StackPhaseLink.image
  rw [halt]
  change some (TM2.stepAux (instructions G (finish G)) (.inr c.var) tapes) = some (complete G word c out)
  simp [instructions,finish,TM2.stepAux,complete,result,List.head?]
  rfl

/-- The uniform encoded generator and the exhaustive raw-query SAT solver
share a tape. Their actual runs execute in sequence on the same machine. -/
theorem run_generated (G : Generator) (input : List Bool) :
    ∃ c : Cfg G, Nonempty (EvalsToInTime (machine G).step (initList (machine G) (inputBits G input)) (some c)
      (G.clock.eval input.length + 2^(3*(G.generate input).length+SATExhaustiveTM.exponentOffset)+2)) ∧
      c.l = none ∧ c.var = .inr (.control (some (decideWord (G.generate input)))) ∧
      c.stk (.inr .answer) = [decideWord (G.generate input)] := by
  let word := G.generate input
  let output := decideWord word
  have first := StackPhaseLink.embed_run (generatePhase G) (generate_injective G) (fun _ => rfl) (blank G)
    G.machine.m (instructions G) (fun _ => rfl) (G.runs input)
  have initialized : RunsIn G (initList (machine G) (inputBits G input))
      (StackPhaseLink.image (generatePhase G) (blank G) (haltList G.machine (outBits G word))) (G.clock.eval input.length) := by
    rw [← initial G input]
    exact first
  obtain ⟨d,search,stop,bits⟩ := SATExhaustiveTM.run_exponential word
  have search := StackPhaseLink.embed_run (decisionPhase G) (decide_injective G) (fun _ => rfl) (held G word)
    SATExhaustiveTM.instructions (instructions G) (fun _ => rfl) search
  have entry := one G (start_decision G word)
  have exit := one G (finish_decision G word d output stop bits)
  have whole := follow G (follow G (follow G initialized entry) search) exit
  have ordered (a b : Nat) : a+1+b+1 = a+b+2 := by omega
  rw [ordered] at whole
  have result : (complete G word d output).stk (.inr .answer) = [output] :=
    (StackPhaseLink.place_here (decisionPhase G) (decide_injective G) _ _ .answer).trans bits
  exact ⟨complete G word d output,whole,rfl,rfl,result⟩

private theorem cast_length {A B : Type} (h : A = B) (w : List A) :
    (cast (congrArg List h) w).length = w.length := by subst B; rfl

private theorem generator_output_bound (G : Generator) (input : List Bool) :
    (G.generate input).length ≤ G.queryClock.eval input.length := by
  let raw : List (G.machine.Γ G.machine.k₀) := inputBits G input
  let output := outBits G (G.generate input)
  have run : Nonempty (EvalsToInTime G.machine.step (initList G.machine raw) (some (haltList G.machine output))
      (G.clock.eval input.length)) := G.runs input
  have size := StackRunSize.length_after_run G.machine run G.machine.k₁
  rw [halt_here] at size
  have initBound : ((initList G.machine raw).stk G.machine.k₁).length ≤ raw.length := by
    by_cases same : G.machine.k₁ = G.machine.k₀
    · rw [same]
      exact (congrArg List.length (init_here G.machine raw)).le
    · rw [init_else G.machine raw _ same]
      exact Nat.zero_le _
  have bound := size.trans (Nat.add_le_add_right initBound _)
  change output.length ≤ raw.length + G.clock.eval input.length*StackRunSize.machineBound G.machine at bound
  have outLen : output.length = (G.generate input).length := cast_length G.outputBool.symm _
  have inLen : raw.length = input.length := cast_length G.inputBool.symm _
  rw [outLen,inLen,Nat.mul_comm (G.clock.eval input.length)] at bound
  simpa only [Generator.queryClock,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C] using bound

def exponent (G : Generator) : Polynomial Nat :=
  G.clock + Polynomial.C 3 * G.queryClock + Polynomial.C (SATExhaustiveTM.exponentOffset+2)

private theorem bounded_sum (a b : Nat) : a+2^b+2 ≤ 2^(a+b+2) := by
  have ha : a ≤ 2^a := by
    induction a with
    | zero => decide
    | succ a ih => rw [pow_succ]; have pos : 0 < (2 : Nat)^a := Nat.pow_pos (by decide); omega
  have one (n : Nat) : 1 ≤ (2 : Nat)^n := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have A : a ≤ 2^(a+b) := ha.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have B : (2 : Nat)^b ≤ 2^(a+b) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  rw [pow_add]
  have base := one (a+b)
  omega

/-- The SAT answer of the uniform interpreter's output is computed
within a single-exponential clock whose exponent is polynomial in the
interpreter input length. -/
theorem run_generated_exponential (G : Generator) (input : List Bool) :
    ∃ c : Cfg G, Nonempty (EvalsToInTime (machine G).step (initList (machine G) (inputBits G input)) (some c)
      (2^((exponent G).eval input.length))) ∧ c.l = none ∧
      c.var = .inr (.control (some (decideWord (G.generate input)))) ∧
      c.stk (.inr .answer) = [decideWord (G.generate input)] := by
  obtain ⟨c,⟨run⟩,halt,state,out⟩ := run_generated G input
  let a := G.clock.eval input.length
  let b := 3*G.queryClock.eval input.length+SATExhaustiveTM.exponentOffset
  have len := generator_output_bound G input
  have exponentBound : 3*(G.generate input).length+SATExhaustiveTM.exponentOffset ≤ b :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 3 len) _
  have stepBound := Nat.add_le_add_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 2) exponentBound) a) 2
  have total := stepBound.trans (bounded_sum a b)
  have symbol : (exponent G).eval input.length = a+b+2 := by
    simp only [exponent,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,a,b]
    omega
  rw [← symbol] at total
  exact ⟨c,⟨⟨run.toEvalsTo,run.steps_le_m.trans total⟩⟩,halt,state,out⟩

end

end NPOracle.SATGeneratedDecisionTM
