import Theoretical.Machines.BitOracle.BitOracleCountModel
import Theoretical.Machines.BitOracle.BitOracleFiniteTrace
import Theoretical.Machines.BitOracle.BitOracleRepeatStep

namespace NPOracle.BitOracleCount

open Turing StateTransition Polynomial BitOracleTime BitOracleReplay BitOracleRepeat BitOracleFinite RawSATBatch

noncomputable section

variable (M : Machine)

open BitMachineCompose

private theorem lift (O : List Bool → Bool) (c d : M.base.Cfg) (h : M.step O c = some d) :
    (lowBit M).step O (image M c) = some (image M d) := by
  obtain ⟨l,v,w⟩ := c
  cases l with
  | none => cases h
  | some l =>
    exact core_step M (fun _ => False) 0 O ⟨some l,v,w⟩ d h

private theorem start (input : List Bool) :
    initial (lowBit M) input = image M (initial M input) := by
  refine congrArg (TM2.Cfg.mk _ (M.base.initialState,false)) ?_
  funext k
  change BitOracleFinite.Stack M at k
  cases k with
  | none => rfl
  | some k =>
    by_cases h : k = M.base.k₀
    · subst k
      exact (init_at (lowBit M).base _).trans (init_at M.base _).symm
    · have ne : some k ≠ (lowBit M).base.k₀ := fun eq => h (Option.some.inj eq)
      exact (init_else (lowBit M).base _ ne).trans (init_else M.base _ h).symm

def digit (a : Nat) (b : Bool) := 2*a + b.toNat

private theorem low_digit (a : Nat) (b : Bool) : (digit a b % 2 == 1) = b := by
  cases b <;> simp [digit,Nat.add_mod]

private theorem scan (O : List Bool → Bool) (xs : List (M.base.Γ M.base.k₁)) (a : Nat)
    (c : BitOracleFinite.Cfg M) (atLabel : c.l = some (.inl (!(a % 2 == 1))))
    (out : c.stk none = []) (remaining : c.stk (some M.base.k₁) = xs) :
    ∃ d : BitOracleFinite.Cfg M, Nonempty (EvalsToInTime ((lowBit M).step O) c (some d) (xs.length+1)) ∧
      d.l = none ∧ d.stk none = [((xs.map M.outputAlphabet).foldl digit a % 2 == 1)] := by
  induction xs generalizing a c with
  | nil =>
    obtain ⟨l,v,w⟩ := c
    change l = _ at atLabel
    subst l
    change w none = [] at out
    change w (some M.base.k₁) = [] at remaining
    let d := TM2.stepAux (program M (.inl (!(a%2 == 1)))) v w
    have step : (lowBit M).step O ⟨some (.inl (!(a%2 == 1))),v,w⟩ = some d := rfl
    refine ⟨d,⟨⟨⟨1,step⟩,le_rfl⟩⟩,?_⟩
    simp [d,program,TM2.stepAux,out,remaining]
  | cons x xs ih =>
    obtain ⟨l,v,w⟩ := c
    change l = _ at atLabel
    subst l
    change w none = [] at out
    change w (some M.base.k₁) = x::xs at remaining
    let d := TM2.stepAux (program M (.inl (!(a%2 == 1)))) v w
    have step : (lowBit M).step O ⟨some (.inl (!(a%2 == 1))),v,w⟩ = some d := rfl
    have label : d.l = some (.inl (!(digit a (M.outputAlphabet x) % 2 == 1))) := by
      simp [d,program,TM2.stepAux,remaining,low_digit]
    have empty : d.stk none = [] := by simp [d,program,TM2.stepAux,remaining,Function.update,out]
    have rest : d.stk (some M.base.k₁) = xs := by simp [d,program,TM2.stepAux,remaining]
    obtain ⟨last,⟨run⟩,halt,value⟩ := ih _ d label empty rest
    exact ⟨last,⟨EvalsToInTime.trans ((lowBit M).step O) 1 (xs.length+1) _ d (some last)
      ⟨⟨1,step⟩,le_rfl⟩ run⟩,halt,value⟩

theorem low_run (O : List Bool → Bool) (coins time : Polynomial Nat) (word : List Bool)
    (tape : Transcript (coins.eval word.length)) (s : List Bool)
    (h : ∃ c : M.base.Cfg, Nonempty (EvalsToInTime (M.step O) (initial M (beforeInput word tape))
      (some c) (time.eval word.length)) ∧ c.l = none ∧ (c.stk M.base.k₁).map M.outputAlphabet = s) :
    DecidesOn (lowBit M) O (beforeInput word tape) ((lowTime M coins time).eval word.length) (decode s % 2 == 1) := by
  obtain ⟨c,ran,halt,rfl⟩ := h
  let input := beforeInput word tape
  have len : input.length = 2*word.length + 1 + coins.eval word.length := by
    simp [input,beforeInput,SATQueryCertificate.frame,ThresholdEncoding.unary]; omega
  have size : ((initial M input).stk M.base.k₁).length ≤ input.length := by
    by_cases eq : M.base.k₁ = M.base.k₀
    · unfold initial; rw [eq,init_at,List.length_map]
    · simp [initial,init_else _ _ eq]
  have bound := (work_size M O ran M.base.k₁).trans (Nat.add_le_add_right size _)
  rw [len] at bound
  have core := map_timed_run (image M) (lift M O) ran
  rw [← start] at core
  have label : (image M c).l = some (.inl (!(0 % 2 == 1))) := by unfold image; rw [halt]; rfl
  obtain ⟨d,⟨last⟩,stop,ans⟩ := scan M O (c.stk M.base.k₁) 0 (image M c) label rfl rfl
  obtain ⟨first⟩ := core
  have full := EvalsToInTime.trans ((lowBit M).step O) _ _ _ _ _ first last
  refine ⟨d,⟨⟨full.toEvalsTo,full.steps_le_m.trans ?_⟩⟩,stop,?_⟩
  · simp only [lowTime,eval_add,eval_mul,eval_C,eval_X]; omega
  · change List.map id (d.stk none) = _
    rw [List.map_id,ans]; rfl

end

end NPOracle.BitOracleCount
