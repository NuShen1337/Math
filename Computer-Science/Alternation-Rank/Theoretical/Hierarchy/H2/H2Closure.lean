import Theoretical.Hierarchy.H2.H2ClosureModel
import Theoretical.Hierarchy.H2.H2Lowness
import Theoretical.Hierarchy.H2.H2LownessLogAdvice
import Theoretical.Hierarchy.Advice.PrefixZeroError
import Theoretical.Hierarchy.Advice.PrefixLoop
import Theoretical.Hierarchy.Advice.AdaptiveBitClosure
import Theoretical.Hierarchy.Toda.TodaRestartCollapse
import Theoretical.Hierarchy.Toda.TodaBatch
import Theoretical.Hierarchy.Toda.TodaSharp
import Theoretical.Hierarchy.Toda.TodaSharpEquality
import Theoretical.Hierarchy.Toda.TodaSharpBits
import Theoretical.Hierarchy.Toda.TodaSharpStream
import Theoretical.Hierarchy.Toda.TodaSharpBitInput
import Theoretical.Hierarchy.Toda.TodaNPOracle
import Theoretical.Machines.BitOracle.BitBatchSubstitution
import Theoretical.Machines.BitOracle.BitOracleFinite
import Theoretical.Machines.BitOracle.BitOracleCount
import Theoretical.Machines.BitOracle.BitOracleCountLowBit
import Theoretical.Machines.BitOracle.BitOracleAmplification
import Theoretical.Hierarchy.Advice.CountReplayTime
import Paper.NegativeRawDirect
import Theoretical.Hierarchy.Advice.RawParityWitness

open scoped BigOperators

namespace NPOracle.H2Closure

open Turing StateTransition Polynomial BitOracleTime BitOracleReplay BitEmit
  SATQueryCertificate RawSATBatch TodaExistential.Timed BitOracleCount
  BinaryResidue ThresholdEncoding PrefixSearch H2Lowness
open BitQuerySubstitution (Returns TracedReturns RandomizedWith front observe)

section ZPPNP

/-- `InZPPNP` (allowing any `NP` oracle) coincides with `PrefixSearch.RestartSAT`. -/
theorem zpp_np_iff_restart_sat {L : List Bool → Prop} : InZPPNP L ↔ RestartSAT L := by
  constructor
  · rintro ⟨O, hO, M, coins, time, works⟩
    obtain ⟨A, t, sub⟩ := replace_random_tapes hO M coins time
    refine ⟨A, coins, t, fun w => ?_⟩
    obtain ⟨res, run, safe, err⟩ := works w
    exact ⟨res, fun u => sub w u (res u).toList (run u), safe, err⟩
  · rintro ⟨M, coins, time, works⟩
    exact ⟨CircuitSATGeneratorTM.SAT, sat_in_np, M, coins, time, works⟩

theorem zpp_np_subset_bpp_np {L : List Bool → Prop} (h : InZPPNP L) : InBPPNP L :=
  restart_bounded (zpp_np_iff_restart_sat.mp h)

theorem zpp_np_ph {L : List Bool → Prop} (h : InZPPNP L) : InPH L :=
  restart_ph (zpp_np_iff_restart_sat.mp h)

theorem zpp_np_expected_runs {L : List Bool → Prop} (h : InZPPNP L) :
    ∃ (M : Machine) (coins time : Polynomial Nat), ∀ w : List Bool,
      ∃ result : Transcript (coins.eval w.length) → Option Bool,
        (∀ t, Returns M answerBit (beforeInput w t) (result t).toList (time.eval w.length)) ∧
        ExpectedAtMost result (3 / 2) ∧
        ∀ k t, retry result k t = none ∨ retry result k t = some (characteristic L w) :=
  restart_runs (zpp_np_iff_restart_sat.mp h)

/-- Finite Markov inequality: if the average step count is at most `E`, strictly
more than `3 * E` steps occurs on at most `1/3` of all tapes. -/
theorem markov_three {Ω : Type} [Fintype Ω] (steps : Ω → Nat) (E : Nat)
    (havg : (∑ t : Ω, steps t) ≤ E * Fintype.card Ω) :
    3 * eventCount Ω (fun t => 3 * E < steps t) ≤ Fintype.card Ω := by
  classical
  let bad := @Finset.filter Ω (fun t => 3 * E < steps t) (fun _ => Classical.propDecidable _) Finset.univ
  have h1 : bad.card * (3 * E + 1) ≤ ∑ t : Ω, steps t := by
    calc bad.card * (3 * E + 1) = ∑ _t ∈ bad, (3 * E + 1) := by simp
      _ ≤ ∑ t ∈ bad, steps t := Finset.sum_le_sum fun t ht => by
          simp only [bad, Finset.mem_filter] at ht; exact ht.2
      _ ≤ ∑ t : Ω, steps t := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have h2 : bad.card * (3 * E + 1) ≤ E * Fintype.card Ω := h1.trans havg
  change 3 * bad.card ≤ Fintype.card Ω
  by_cases hE : E = 0
  · subst hE; simp at h2; simp [h2]
  · nlinarith [Nat.pos_of_ne_zero hE]

/-- Step-bounded simulation of an arbitrary oracle machine `M` for `unary k ++ raw`:
executes `M` on `raw` for at most `k` transitions; if `M` halts within `k` steps,
copies `M`'s output stack, otherwise outputs `[]`. -/
private inductive BStack (K : Type)
  | base (k : K) | input | fuel | rev | output
  deriving DecidableEq

private def bAlpha (M : Machine) : BStack M.base.K → Type
  | .base k => M.base.Γ k
  | _ => Bool

private inductive BLabel (Λ : Type)
  | readFuel | copyIn | restoreIn | run (l : Λ) | dumpOut | writeOut | abort
  deriving DecidableEq

private def bPhase (M : Machine) :
    StackPhaseLink.Phase M.base.Γ M.base.Λ M.base.σ (bAlpha M) (BLabel M.base.Λ) (M.base.σ × Option Bool) where
  slot := .base
  alphabet _ := rfl
  load := Prod.fst
  save r := (r, none)
  label := .run
  stop := .dumpOut

private def bInstructions (M : Machine) :
    BLabel M.base.Λ → TM2.Stmt (bAlpha M) (BLabel M.base.Λ) (M.base.σ × Option Bool)
  | .readFuel => .pop .input (fun r b => (r.1, b)) (.branch (fun r => r.2 == some true)
      (.push .fuel (fun _ => true) (.goto fun _ => .readFuel))
      (.goto fun _ => .copyIn))
  | .copyIn => .pop .input (fun r b => (r.1, b)) (.branch (fun r => r.2.isSome)
      (.push .rev (fun r => r.2.getD false) (.goto fun _ => .copyIn))
      (.goto fun _ => .restoreIn))
  | .restoreIn => .pop .rev (fun r b => (r.1, b)) (.branch (fun r => r.2.isSome)
      (.push (.base M.base.k₀) (fun r => M.inputAlphabet.symm (r.2.getD false)) (.goto fun _ => .restoreIn))
      (.load (fun _ => (M.base.initialState, none)) (.goto fun _ => .run M.base.main)))
  | .run l => .pop .fuel (fun r b => (r.1, b)) (.branch (fun r => r.2.isSome)
      (.load (fun r => (r.1, none)) (StackPhaseLink.code (bPhase M) (M.base.m l)))
      .halt)
  | .dumpOut => .pop (.base M.base.k₁) (fun r b => (r.1, b.map M.outputAlphabet))
      (.branch (fun r => r.2.isSome)
        (.push .rev (fun r => r.2.getD false) (.goto fun _ => .dumpOut))
        (.goto fun _ => .writeOut))
  | .writeOut => .pop .rev (fun r b => (r.1, b)) (.branch (fun r => r.2.isSome)
      (.push .output (fun r => r.2.getD false) (.goto fun _ => .writeOut))
      .halt)
  | .abort => .halt

private instance instFinBStack {K : Type} [Fintype K] : Fintype (BStack K) :=
  Fintype.ofEquiv (K ⊕ Fin 4)
    { toFun := Sum.elim .base fun i => match i with | 0 => .input | 1 => .fuel | 2 => .rev | 3 => .output
      invFun := fun | .base k => .inl k | .input => .inr 0 | .fuel => .inr 1 | .rev => .inr 2 | .output => .inr 3
      left_inv := fun s => by rcases s with k | i; rfl; fin_cases i <;> rfl
      right_inv := fun s => by cases s <;> rfl }

private instance instFinBLabel {Λ : Type} [Fintype Λ] : Fintype (BLabel Λ) :=
  Fintype.ofEquiv (Λ ⊕ Fin 6)
    { toFun := Sum.elim .run fun i => match i with
        | 0 => .readFuel | 1 => .copyIn | 2 => .restoreIn | 3 => .dumpOut | 4 => .writeOut | 5 => .abort
      invFun := fun
        | .run l => .inl l | .readFuel => .inr 0 | .copyIn => .inr 1 | .restoreIn => .inr 2
        | .dumpOut => .inr 3 | .writeOut => .inr 4 | .abort => .inr 5
      left_inv := fun s => by rcases s with l | i; rfl; fin_cases i <;> rfl
      right_inv := fun s => by cases s <;> rfl }

private noncomputable def boundedMachine (M : Machine) : Machine :=
  letI := M.base.kFin
  letI := M.base.ΛFin
  letI := M.base.σFin
  { base :=
      { K := BStack M.base.K
        Γ := bAlpha M
        Λ := BLabel M.base.Λ
        σ := M.base.σ × Option Bool
        k₀ := .input
        k₁ := .output
        main := .readFuel
        initialState := (M.base.initialState, none)
        Γk₀Fin := inferInstanceAs (Fintype Bool)
        m := bInstructions M }
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    queryStack := .base M.queryStack
    queryAlphabet := M.queryAlphabet
    calls := fun | .run l => M.calls l | _ => false
    resume := fun
      | .run l, b => .pop .fuel (fun r x => (r.1, x)) (.branch (fun r => r.2.isSome)
          (.load (fun r => (r.1, none)) (StackPhaseLink.code (bPhase M) (M.resume l b)))
          .halt)
      | _, _ => .halt }

private def bBank (M : Machine) (w : ∀ k, List (M.base.Γ k)) (inp fu rv out : List Bool) :
    ∀ k, List (bAlpha M k)
  | .base k => w k
  | .input => inp
  | .fuel => fu
  | .rev => rv
  | .output => out

private theorem bStep_one (M : Machine) (O : List Bool → Bool) {a b : M.base.Cfg}
    (h : M.step O a = some b) (k : Nat) (ob : Option Bool) :
    match a.l with
    | none => False
    | some l =>
      (boundedMachine M).step O ⟨some (.run l), (a.var, ob), bBank M a.stk [] (List.replicate (k + 1) true) [] []⟩ =
        some ⟨some (b.l.elim .dumpOut .run), (b.var, none), bBank M b.stk [] (List.replicate k true) [] []⟩ := by
  obtain ⟨l, reg, stk⟩ := a
  cases l with
  | none => cases h
  | some l =>
    dsimp only
    let frame (s : BStack M.base.K) : List (bAlpha M s) :=
      match s with | .fuel => List.replicate k true | _ => []
    have hplace (t : ∀ i, List (M.base.Γ i)) :
        StackPhaseLink.place (bPhase M) frame t = bBank M t [] (List.replicate k true) [] [] := by
      apply StackPhaseLink.place_agrees (bPhase M) (fun _ _ e => BStack.base.inj e)
      · exact fun _ => rfl
      · rintro (_ | _ | _ | _ | _) hn
        · exact (hn ⟨_, rfl⟩).elim
        all_goals rfl
    have hupd : Function.update (bBank M stk [] (List.replicate (k + 1) true) [] []) .fuel
        (List.replicate k true) = bBank M stk [] (List.replicate k true) [] [] := by
      funext s; cases s <;> rfl
    cases ec : M.calls l with
    | false =>
      have hb : TM2.stepAux (M.base.m l) reg stk = b := by
        simp [Machine.step, FinTM2.step, TM2.step, ec] at h
        exact Option.some.inj h
      have hsim := StackPhaseLink.code_aux (bPhase M) (fun _ _ e => BStack.base.inj e) (fun _ => rfl)
        frame (M.base.m l) reg stk
      unfold StackPhaseLink.image at hsim
      rw [hb, hplace, hplace] at hsim
      have hst : (boundedMachine M).step O
          ⟨some (.run l), (reg, ob), bBank M stk [] (List.replicate (k + 1) true) [] []⟩ =
          some (TM2.stepAux (bInstructions M (.run l)) (reg, ob)
            (bBank M stk [] (List.replicate (k + 1) true) [] [])) := by
        unfold Machine.step; dsimp only [boundedMachine, FinTM2.step, TM2.step]
        simp only [ec, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hst]
      simp only [bInstructions, TM2.stepAux, bBank, List.replicate_succ]
      erw [show Function.update (bBank M stk [] (true :: List.replicate k true) [] []) .fuel
          (List.replicate k true) = bBank M stk [] (List.replicate k true) [] [] from hupd, hsim]
      rfl
    | true =>
      have hb : TM2.stepAux (M.resume l (O ((stk M.queryStack).map M.queryAlphabet))) reg stk = b := by
        simp [Machine.step, ec] at h
        exact Option.some.inj h
      have hsim := StackPhaseLink.code_aux (bPhase M) (fun _ _ e => BStack.base.inj e) (fun _ => rfl)
        frame (M.resume l (O ((stk M.queryStack).map M.queryAlphabet))) reg stk
      unfold StackPhaseLink.image at hsim
      rw [hb, hplace, hplace] at hsim
      have hst : (boundedMachine M).step O
          ⟨some (.run l), (reg, ob), bBank M stk [] (List.replicate (k + 1) true) [] []⟩ =
          some (TM2.stepAux ((boundedMachine M).resume (.run l) (O ((stk M.queryStack).map M.queryAlphabet)))
            (reg, ob) (bBank M stk [] (List.replicate (k + 1) true) [] [])) := by
        unfold Machine.step; dsimp only [boundedMachine, bBank]
        simp only [ec, ↓reduceIte]; rfl
      rw [hst]
      simp only [boundedMachine, TM2.stepAux, bBank, List.replicate_succ]
      erw [show Function.update (bBank M stk [] (true :: List.replicate k true) [] []) .fuel
          (List.replicate k true) = bBank M stk [] (List.replicate k true) [] [] from hupd, hsim]
      rfl

private theorem bounded_run (M : Machine) (O : List Bool → Bool) (raw : List Bool)
    (out : List Bool) (s k : Nat) (h : Returns M O raw out s) :
    ∃ res : List Bool, (res = [] ∨ res = out) ∧ (s ≤ k → res = out) ∧
      Returns (boundedMachine M) O (unary k ++ raw) res
        (k + 1 + (raw.length + 1) + (raw.length + 1) + k + 1 +
          (raw.length + k * BitOracleRepeat.growth M + 1) * 2) := by
  let B := boundedMachine M
  let Seg (a b : B.base.Cfg) (t : Nat) := Nonempty (EvalsToInTime (B.step O) a (some b) t)
  have one : ∀ {a b}, B.step O a = some b → Seg a b 1 := fun h => ⟨⟨⟨1, h⟩, le_rfl⟩⟩
  have join : ∀ {a b c p q}, Seg a b p → Seg b c q → Seg a c (p + q) := by
    intro a b c p q ⟨r1⟩ ⟨r2⟩; rw [Nat.add_comm]; exact ⟨EvalsToInTime.trans _ p q _ _ _ r1 r2⟩
  have wek : ∀ {a b p q}, Seg a b p → p ≤ q → Seg a b q := by
    intro a b p q ⟨r⟩ le; exact ⟨⟨r.toEvalsTo, r.steps_le_m.trans le⟩⟩
  have hread : ∀ (m f : Nat) (ob : Option Bool),
      ∃ ob', Seg ⟨some .readFuel, (M.base.initialState, ob), bBank M (fun _ => []) (unary m ++ raw) (List.replicate f true) [] []⟩
        ⟨some .copyIn, (M.base.initialState, ob'), bBank M (fun _ => []) raw (List.replicate (m + f) true) [] []⟩ (m + 1) := by
    intro m; induction m with
    | zero =>
      intro f ob
      refine ⟨some false, one ?_⟩
      change some (TM2.stepAux (bInstructions M .readFuel) _ _) = _
      refine congrArg some ?_
      change ({ l := some .copyIn, var := (M.base.initialState, some false), stk := _ } : B.base.Cfg) = _
      rw [Nat.zero_add]
      refine congrArg (TM2.Cfg.mk _ _) (funext fun t => by cases t <;> rfl)
    | succ m ih =>
      intro f ob
      have st : Seg ⟨some .readFuel, (M.base.initialState, ob), bBank M (fun _ => []) (unary (m + 1) ++ raw) (List.replicate f true) [] []⟩
          ⟨some .readFuel, (M.base.initialState, some true), bBank M (fun _ => []) (unary m ++ raw) (List.replicate (f + 1) true) [] []⟩ 1 := by
        apply one
        change some (TM2.stepAux (bInstructions M .readFuel) _ _) = _
        refine congrArg some ?_
        change ({ l := some .readFuel, var := (M.base.initialState, some true), stk := _ } : B.base.Cfg) = _
        refine congrArg (TM2.Cfg.mk _ _) (funext fun t => by cases t <;> rfl)
      obtain ⟨ob', rest⟩ := ih (f + 1) (some true)
      rw [show m + (f + 1) = m + 1 + f by omega] at rest
      exact ⟨ob', wek (join st rest) (by omega)⟩
  have hcopy : ∀ (xs rv : List Bool) (ob : Option Bool),
      ∃ ob', Seg ⟨some .copyIn, (M.base.initialState, ob), bBank M (fun _ => []) xs (List.replicate k true) rv []⟩
        ⟨some .restoreIn, (M.base.initialState, ob'), bBank M (fun _ => []) [] (List.replicate k true) (xs.reverse ++ rv) []⟩ (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
      intro rv ob; refine ⟨none, one ?_⟩
      change some (TM2.stepAux (bInstructions M .copyIn) _ _) = _
      refine congrArg some ?_
      change ({ l := some .restoreIn, var := (M.base.initialState, none), stk := _ } : B.base.Cfg) = _
      refine congrArg (TM2.Cfg.mk _ _) (funext fun t => by cases t <;> rfl)
    | cons x xs ih =>
      intro rv ob
      have st : Seg ⟨some .copyIn, (M.base.initialState, ob), bBank M (fun _ => []) (x :: xs) (List.replicate k true) rv []⟩
          ⟨some .copyIn, (M.base.initialState, some x), bBank M (fun _ => []) xs (List.replicate k true) (x :: rv) []⟩ 1 := by
        apply one; change some (TM2.stepAux (bInstructions M .copyIn) _ _) = _
        refine congrArg some ?_
        change ({ l := some .copyIn, var := (M.base.initialState, some x), stk := _ } : B.base.Cfg) = _
        refine congrArg (TM2.Cfg.mk _ _) (funext fun t => by cases t <;> rfl)
      obtain ⟨ob', rest⟩ := ih (x :: rv) (some x)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ⟨ob', wek (join st rest) (by simp; omega)⟩
  have hrest : ∀ (rv : List Bool) (acc : List (M.base.Γ M.base.k₀)) (ob : Option Bool),
      letI := M.base.kDecidableEq
      Seg ⟨some .restoreIn, (M.base.initialState, ob),
          bBank M (Function.update (fun _ => []) M.base.k₀ acc) [] (List.replicate k true) rv []⟩
        ⟨some (.run M.base.main), (M.base.initialState, none),
          bBank M (Function.update (fun _ => []) M.base.k₀ (rv.reverse.map M.inputAlphabet.symm ++ acc))
            [] (List.replicate k true) [] []⟩ (rv.length + 1) := by
    intro rv; induction rv with
    | nil =>
      intro acc ob; apply one
      change some (TM2.stepAux (bInstructions M .restoreIn) _ _) = _
      refine congrArg some ?_
      change ({ l := some (.run M.base.main), var := (M.base.initialState, none), stk := _ } : B.base.Cfg) = _
      refine congrArg (TM2.Cfg.mk _ _) (funext fun t => by cases t <;> rfl)
    | cons x rv ih =>
      intro acc ob
      let := M.base.kDecidableEq
      have st : Seg ⟨some .restoreIn, (M.base.initialState, ob),
          bBank M (Function.update (fun _ => []) M.base.k₀ acc) [] (List.replicate k true) (x :: rv) []⟩
        ⟨some .restoreIn, (M.base.initialState, some x),
          bBank M (Function.update (fun _ => []) M.base.k₀ (M.inputAlphabet.symm x :: acc)) [] (List.replicate k true) rv []⟩ 1 := by
        apply one; change some (TM2.stepAux (bInstructions M .restoreIn) _ _) = _
        refine congrArg some ?_
        change ({ l := some .restoreIn, var := (M.base.initialState, some x), stk := _ } : B.base.Cfg) = _
        refine congrArg (TM2.Cfg.mk _ _) (funext fun t => ?_)
        cases t with
        | base j =>
          by_cases e : j = M.base.k₀
          · subst e; simp [bBank]; rfl
          · simp [bBank, e]; rfl
        | _ => rfl
      have hr := ih (M.inputAlphabet.symm x :: acc) (some x)
      simp only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
      exact wek (join st hr) (by simp; omega)
  have hdump : ∀ (reg : M.base.σ) (stk : ∀ i, List (M.base.Γ i)) (f : Nat) (rv : List Bool) (ob : Option Bool),
      ∃ reg' stk' ob', Seg ⟨some .dumpOut, (reg, ob), bBank M stk [] (List.replicate f true) rv []⟩
        ⟨some .writeOut, (reg', ob'), bBank M stk' [] (List.replicate f true)
          (((stk M.base.k₁).map M.outputAlphabet).reverse ++ rv) []⟩ ((stk M.base.k₁).length + 1) := by
    intro reg stk f rv ob
    let := M.base.kDecidableEq
    generalize hxs : stk M.base.k₁ = xs
    induction xs generalizing stk rv ob with
    | nil =>
      refine ⟨reg, stk, none, one ?_⟩
      change some (TM2.stepAux (bInstructions M .dumpOut) _ _) = _
      refine congrArg some ?_
      dsimp only [bInstructions, TM2.stepAux, bBank]; rw [hxs]
      change ({ l := some .writeOut, var := (reg, none), stk := _ } : B.base.Cfg) = _
      refine congrArg (TM2.Cfg.mk _ _) (funext fun t => ?_)
      cases t with
      | base j =>
        by_cases e : j = M.base.k₁
        · subst e; simp [bBank, hxs]; rfl
        · simp [bBank, e]; rfl
      | _ => rfl
    | cons x xs ih =>
      have st : Seg ⟨some .dumpOut, (reg, ob), bBank M stk [] (List.replicate f true) rv []⟩
          ⟨some .dumpOut, (reg, some (M.outputAlphabet x)),
            bBank M (Function.update stk M.base.k₁ xs) [] (List.replicate f true) (M.outputAlphabet x :: rv) []⟩ 1 := by
        apply one; change some (TM2.stepAux (bInstructions M .dumpOut) _ _) = _
        refine congrArg some ?_
        dsimp only [bInstructions, TM2.stepAux, bBank]; rw [hxs]
        change ({ l := some .dumpOut, var := (reg, some (M.outputAlphabet x)), stk := _ } : B.base.Cfg) = _
        refine congrArg (TM2.Cfg.mk _ _) (funext fun t => ?_)
        cases t with
        | base j =>
          by_cases e : j = M.base.k₁
          · subst e; simp [bBank]; rfl
          · simp [bBank, e]; rfl
        | _ => rfl
      obtain ⟨reg', stk', ob', hr⟩ := ih (Function.update stk M.base.k₁ xs) (M.outputAlphabet x :: rv) (some _) (by simp)
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ⟨reg', stk', ob', wek (join st hr) (by simp only [List.length_cons]; omega)⟩
  have hwrite : ∀ (reg : M.base.σ) (stk : ∀ i, List (M.base.Γ i)) (f : Nat) (rv acc : List Bool) (ob : Option Bool),
      ∃ d : B.base.Cfg, Seg ⟨some .writeOut, (reg, ob), bBank M stk [] (List.replicate f true) rv acc⟩ d (rv.length + 1) ∧
        d.l = none ∧ d.stk .output = rv.reverse ++ acc := by
    intro reg stk f rv; induction rv with
    | nil =>
      intro acc ob
      let d0 : B.base.Cfg := ⟨none, (reg, none), bBank M stk [] (List.replicate f true) [] acc⟩
      refine ⟨d0, one ?_, rfl, rfl⟩
      change some (TM2.stepAux (bInstructions M .writeOut) _ _) = _
      refine congrArg some ?_
      change ({ l := none, var := (reg, none), stk := _ } : B.base.Cfg) = _
      refine congrArg (TM2.Cfg.mk _ _) (funext fun t => by cases t <;> rfl)
    | cons x rv ih =>
      intro acc ob
      have st : Seg ⟨some .writeOut, (reg, ob), bBank M stk [] (List.replicate f true) (x :: rv) acc⟩
          ⟨some .writeOut, (reg, some x), bBank M stk [] (List.replicate f true) rv (x :: acc)⟩ 1 := by
        apply one; change some (TM2.stepAux (bInstructions M .writeOut) _ _) = _
        refine congrArg some ?_
        change ({ l := some .writeOut, var := (reg, some x), stk := _ } : B.base.Cfg) = _
        refine congrArg (TM2.Cfg.mk _ _) (funext fun t => by cases t <;> rfl)
      obtain ⟨d, hr, stop, dout⟩ := ih (x :: acc) (some x)
      exact ⟨d, wek (join st hr) (by simp; omega), stop, by simpa using dout⟩
  have hsim : ∀ {c e : M.base.Cfg} {n : Nat} {log : List (List Bool)},
      Trace (M.step O) M.queryAt c e n log → e.l = none →
      ∀ (f : Nat) (ob : Option Bool),
        (n ≤ f → ∃ ob', Seg ⟨some (c.l.elim .dumpOut .run), (c.var, ob), bBank M c.stk [] (List.replicate f true) [] []⟩
          ⟨some .dumpOut, (e.var, ob'), bBank M e.stk [] (List.replicate (f - n) true) [] []⟩ n) ∧
        (f < n → ∃ d : B.base.Cfg, Seg ⟨some (c.l.elim .dumpOut .run), (c.var, ob), bBank M c.stk [] (List.replicate f true) [] []⟩
          d (f + 1) ∧ d.l = none ∧ d.stk .output = []) := by
    intro c e n log htr he
    induction htr with
    | refl a =>
      intro f ob
      refine ⟨fun _ => ⟨ob, by simp only [he, Nat.sub_zero]; exact ⟨⟨⟨0, rfl⟩, le_rfl⟩⟩⟩,
              fun hf => by omega⟩
    | @next a b _ r rest step _ ih =>
      intro f ob
      have hal : ∃ l, a.l = some l := by
        obtain ⟨l, reg, stk⟩ := a
        cases l with
        | none => cases step
        | some l => exact ⟨l, rfl⟩
      obtain ⟨l, hl⟩ := hal
      constructor
      · intro hle
        cases f with
        | zero => omega
        | succ f =>
          have hs := bStep_one M O step f ob
          rw [hl] at hs ⊢
          obtain ⟨ob', hr⟩ := (ih he f none).1 (by omega)
          rw [Nat.succ_sub_succ]
          exact ⟨ob', wek (join (one hs) hr) (by omega)⟩
      · intro hlt
        cases f with
        | zero =>
          let abortCfg : B.base.Cfg := ⟨none, (a.var, none), bBank M a.stk [] [] [] []⟩
          have st : B.step O ⟨some (.run l), (a.var, ob), bBank M a.stk [] [] [] []⟩ = some abortCfg := by
            cases ec : M.calls l with
            | false =>
              have hs : B.step O ⟨some (.run l), (a.var, ob), bBank M a.stk [] [] [] []⟩ =
                  some (TM2.stepAux (bInstructions M (.run l)) (a.var, ob) (bBank M a.stk [] [] [] [])) := by
                unfold Machine.step; dsimp only [B, boundedMachine, FinTM2.step, TM2.step]
                simp only [ec, Bool.false_eq_true, ↓reduceIte]; rfl
              rw [hs]; refine congrArg some ?_
              change ({ l := none, var := (a.var, none), stk := _ } : B.base.Cfg) = _
              refine congrArg (TM2.Cfg.mk _ _) (funext fun t => by cases t <;> rfl)
            | true =>
              have hs : B.step O ⟨some (.run l), (a.var, ob), bBank M a.stk [] [] [] []⟩ =
                  some (TM2.stepAux ((boundedMachine M).resume (.run l) (O ((a.stk M.queryStack).map M.queryAlphabet)))
                    (a.var, ob) (bBank M a.stk [] [] [] [])) := by
                unfold Machine.step; dsimp only [B, boundedMachine, bBank]
                simp only [ec, ↓reduceIte]; rfl
              rw [hs]; refine congrArg some ?_
              change ({ l := none, var := (a.var, none), stk := _ } : B.base.Cfg) = _
              refine congrArg (TM2.Cfg.mk _ _) (funext fun t => by cases t <;> rfl)
          rw [hl]; exact ⟨abortCfg, one st, rfl, rfl⟩
        | succ f =>
          have hs := bStep_one M O step f ob
          rw [hl] at hs ⊢
          obtain ⟨d, hr, stop, dout⟩ := (ih he f none).2 (by omega)
          exact ⟨d, wek (join (one hs) hr) (by omega), stop, dout⟩
  obtain ⟨d, ran, stop, dout⟩ := h
  obtain ⟨log, n, hns, htr⟩ := TraceWithin.of_run M.queryAt ran
  have hinitB : initial B (unary k ++ raw) =
      ⟨some .readFuel, (M.base.initialState, none), bBank M (fun _ => []) (unary k ++ raw) [] [] []⟩ := by
    refine congrArg (TM2.Cfg.mk _ _) ?_
    funext t; cases t with
    | input =>
      exact (BitMachineCompose.init_at B.base _).trans (by
        change (unary k ++ raw).map id = _; exact List.map_id _)
    | base j => exact BitMachineCompose.init_else B.base ((unary k ++ raw).map B.inputAlphabet.symm) (k := .base j) (fun h => by cases h)
    | fuel => exact BitMachineCompose.init_else B.base ((unary k ++ raw).map B.inputAlphabet.symm) (k := .fuel) (fun h => by cases h)
    | rev => exact BitMachineCompose.init_else B.base ((unary k ++ raw).map B.inputAlphabet.symm) (k := .rev) (fun h => by cases h)
    | output => exact BitMachineCompose.init_else B.base ((unary k ++ raw).map B.inputAlphabet.symm) (k := .output) (fun h => by cases h)
  have hinitM : bBank M (Function.update (fun _ => []) M.base.k₀ (raw.map M.inputAlphabet.symm)) [] (List.replicate k true) [] [] =
      bBank M (initial M raw).stk [] (List.replicate k true) [] [] := by
    funext t; cases t with
    | base j =>
      by_cases e : j = M.base.k₀
      · subst e
        simp only [bBank, Function.update_self]
        exact (BitMachineCompose.init_at M.base _).symm
      · simp only [bBank, Function.update_of_ne e]
        exact (BitMachineCompose.init_else M.base _ e).symm
    | _ => rfl
  obtain ⟨ob1, hr1⟩ := hread k 0 none
  rw [Nat.add_zero] at hr1
  obtain ⟨ob2, hr2⟩ := hcopy raw [] ob1
  rw [List.append_nil] at hr2
  have hr3 := hrest raw.reverse [] ob2
  rw [List.reverse_reverse, List.length_reverse, List.append_nil,
    show Function.update (fun _ => []) M.base.k₀ ([] : List (M.base.Γ M.base.k₀)) = fun _ => [] by
      funext j; by_cases e : j = M.base.k₀ <;> simp [e], hinitM] at hr3
  have hpre := join (join hr1 hr2) hr3
  rw [List.replicate_zero, ← hinitB] at hpre
  by_cases hnk : n ≤ k
  · obtain ⟨ob3, hr4⟩ := (hsim htr stop k none).1 hnk
    obtain ⟨reg', stk', ob4, hr5⟩ := hdump d.var d.stk (k - n) [] ob3
    rw [List.append_nil, dout] at hr5
    obtain ⟨endCfg, hr6, estop, eout⟩ := hwrite reg' stk' (k - n) out.reverse [] ob4
    rw [List.length_reverse] at hr6
    rw [List.reverse_reverse, List.append_nil] at eout
    have hranK : Nonempty (EvalsToInTime (M.step O) (initial M raw) (some d) k) :=
      TraceWithin.to_run (⟨n, hnk, htr⟩ : TraceWithin (M.step O) M.queryAt (initial M raw) d k log)
    have hinitSz : ((initial M raw).stk M.base.k₁).length ≤ raw.length := by
      by_cases e : M.base.k₁ = M.base.k₀
      · rw [e, initial, BitMachineCompose.init_at, List.length_map]
      · simp [initial, BitMachineCompose.init_else M.base _ e]
    have hdlen : (d.stk M.base.k₁).length ≤ raw.length + k * BitOracleRepeat.growth M :=
      (BitOracleRepeat.work_size M O hranK M.base.k₁).trans (Nat.add_le_add_right hinitSz _)
    have houtlen : out.length = (d.stk M.base.k₁).length := by rw [← dout, List.length_map]
    refine ⟨out, Or.inr rfl, fun _ => rfl, endCfg, ?_, estop, (List.map_id _).trans eout⟩
    exact wek (join (join (join hpre hr4) hr5) hr6) (by omega)
  · obtain ⟨endCfg, hr4, estop, eout⟩ := (hsim htr stop k none).2 (by omega)
    refine ⟨[], Or.inl rfl, fun hsk => by omega, endCfg, ?_, estop, (List.map_id _).trans eout⟩
    exact wek (join hpre hr4) (by omega)

theorem zpp_np_of_expected_steps {L : List Bool → Prop} (h : InZPPNPExpectedSteps L) :
    InZPPNP L := by
  obtain ⟨O, hO, M, coins, expected, works⟩ := h
  choose steps hsteps havg using works
  let Dom := Σ w : List Bool, Transcript (coins.eval w.length)
  let src (a : Dom) := beforeInput a.1 a.2
  obtain ⟨hw, _⟩ := read_frame (s := src) (w := Sigma.fst) (r := fun a => List.ofFn a.2) (Writes.input src)
  let K : Polynomial Nat := C 3 * expected
  have hK (n : Nat) : K.eval n = 3 * expected.eval n := by simp [K]
  have hfuel : Writes src (fun a => unary (K.eval a.1.length)) :=
    ((Counts.constant _ 3).mul (hw.length.eval expected)).unary.eq fun a => by rw [hK]
  have hprep : Writes src (fun a => unary (K.eval a.1.length) ++ src a) :=
    hfuel.append (Writes.input src)
  let rawLen : Polynomial Nat := C 2 * X + 1 + coins
  let bTime : Polynomial Nat :=
    K + 1 + (rawLen + 1) + (rawLen + 1) + K + 1 + (rawLen + K * C (BitOracleRepeat.growth M) + 1) * C 2
  have hlen (a : Dom) : (src a).length = rawLen.eval a.1.length := by
    simp [src, rawLen, beforeInput, frame, unary_length]; omega
  have hex (a : Dom) := bounded_run M (characteristic O) (src a) [characteristic L a.1]
    (steps a.1 a.2) (K.eval a.1.length) (hsteps a.1 a.2)
  choose res hres_or hres_fast hres_run using hex
  have hrun' (a : Dom) : Returns (boundedMachine M) (characteristic O)
      (unary (K.eval a.1.length) ++ src a) (res a) (bTime.eval a.1.length) := by
    have r := hres_run a
    rw [hlen a] at r
    simpa only [bTime, eval_add, eval_mul, eval_one, eval_C] using r
  obtain ⟨A, p, hA⟩ := hprep.thenOracle (n := fun a => a.1.length) (z := res) rawLen bTime hlen hrun'
  classical
  refine ⟨O, hO, A, coins, p, fun w => ?_⟩
  let result (t : Transcript (coins.eval w.length)) : Option Bool :=
    if res ⟨w, t⟩ = [] then none else some (characteristic L w)
  refine ⟨result, fun t => ?_, fun t => ?_, ?_⟩
  · have htl : (result t).toList = res ⟨w, t⟩ := by
      rcases hres_or ⟨w, t⟩ with he | he <;> simp [result, he]
    rw [htl]; exact hA ⟨w, t⟩
  · unfold result; split <;> simp
  · refine (Nat.mul_le_mul_left 3 (eventCount_mono ?_)).trans (markov_three (steps w) (expected.eval w.length) (havg w))
    intro t ht
    by_contra hle
    have hne : res ⟨w, t⟩ = [characteristic L w] := hres_fast ⟨w, t⟩ (by dsimp only at hle ⊢; rw [hK]; omega)
    simp [result, hne] at ht

end ZPPNP

section BatchAndExact

theorem in_exact_np_batch_eventually {f : List Bool → Nat} (h : InExactNPBatch f) :
    EventuallyExactNPBatch f := by
  obtain ⟨O, hO, M, coins, time, works⟩ := h
  exact ⟨O, hO, 0, M, coins, time, fun w _ => works w⟩

theorem eventually_exact_np_batch_implies_eventually_exact {f : List Bool → Nat}
    (h : EventuallyExactNPBatch f) : EventuallyExactNP f := by
  obtain ⟨O, hO, cut, M, coins, time, works⟩ := h
  refine ⟨O, hO, cut, M, coins, time, fun w hw => ?_⟩
  obtain ⟨qs, out, run, err⟩ := works w hw
  refine ⟨out (characteristic O), fun t => ?_, err⟩
  obtain ⟨d, tr, stop, dout⟩ := run (characteristic O) t
  exact ⟨d, tr.to_run, stop, dout⟩

theorem eventually_batch_np_iff {L : List Bool → Prop} : EventuallyBatchNP L ↔ InBPPNPBatch L := by
  constructor
  · rintro ⟨O, hO, cut, M, coins, time, works⟩
    obtain ⟨G, hG⟩ := sat_reduction hO
    have equiv : answerBit ∘ G.generate = characteristic O := by
      funext w; apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply, answerBit, characteristic, decide_eq_true_eq, hG]
    let sub := GeneratedBitQuery.machine G
    let p := GeneratedBitQuery.time G
    let size : Polynomial Nat := X + 1 + X + coins
    let clk := BitQuerySubstitution.clock M size time p
    have hev : BitOracleFinite.EventuallyBatch L := by
      refine ⟨cut, BitQuerySubstitution.substitute M sub, coins, clk, fun w hw => ?_⟩
      obtain ⟨qs, out, run, err⟩ := works w hw
      refine ⟨fun t => (qs t).map G.generate, fun A t => out (A ∘ G.generate) t, fun A t => ?_, ?_⟩
      · have ans := GeneratedBitQuery.traced G A
        have r := BitQuerySubstitution.replay_trace (M := M) (inputSize := size) (p := time)
          (n := w.length) ans (by
            simp only [size, beforeInput, frame, List.length_append, unary_length, List.length_ofFn,
              eval_add, eval_X, eval_one]) (run (A ∘ G.generate) t)
        exact r
      · change 3 * eventCount _ (fun t => out (answerBit ∘ G.generate) t ≠ characteristic L w) ≤ _
        rw [equiv]; exact err
    exact batch_np_iff_sat.mpr ((BitOracleFinite.batch_iff L).mp hev)
  · rintro ⟨O, hO, A, err⟩
    exact ⟨O, hO, 0, A.machine, A.coins, A.time, fun w _ => ⟨A.batch w, fun K => A.output K w, fun K t => A.runs K w t, err w⟩⟩

private theorem lowBit_traced (M : Machine) (O : List Bool → Bool) (coins time : Polynomial Nat)
    (word : List Bool) (tape : Transcript (coins.eval word.length)) (s : List Bool)
    (qs : List (List Bool))
    (h : TracedReturns M O (beforeInput word tape) s (time.eval word.length) qs) :
    TracedReturns (lowBit M) O (beforeInput word tape) [decode s % 2 == 1]
      ((lowTime M coins time).eval word.length) qs := by
  obtain ⟨c, tr, halt, rfl⟩ := h
  have liftStep (a b : M.base.Cfg) (hs : M.step O a = some b) :
      (lowBit M).step O (BitOracleFinite.image M a) = some (BitOracleFinite.image M b) := by
    obtain ⟨l, v, w⟩ := a
    cases l with
    | none => cases hs
    | some l => exact BitOracleFinite.core_step M (fun _ => False) 0 O ⟨some l, v, w⟩ b hs
  have liftAsk (a : M.base.Cfg) :
      (lowBit M).queryAt (BitOracleFinite.image M a) = M.queryAt a := by
    obtain ⟨l, v, w⟩ := a
    cases l with
    | none => rfl
    | some l =>
      change (if M.calls l then some _ else none) = if M.calls l then some _ else none
      rfl
  have core := TraceWithin.map (BitOracleFinite.image M) liftStep (fun a _ _ => liftAsk a) tr
  have hstart : initial (lowBit M) (beforeInput word tape) =
      BitOracleFinite.image M (initial M (beforeInput word tape)) := by
    let := M.base.kDecidableEq
    refine congrArg (TM2.Cfg.mk _ (M.base.initialState, false)) ?_
    funext k; cases k with
    | none => rfl
    | some k =>
      by_cases e : k = M.base.k₀
      · subst e; exact (BitMachineCompose.init_at (lowBit M).base _).trans (BitMachineCompose.init_at M.base _).symm
      · exact (BitMachineCompose.init_else (lowBit M).base _ (fun h => e (Option.some.inj h))).trans
          (BitMachineCompose.init_else M.base _ e).symm
  rw [← hstart] at core
  have scanSilent : ∀ (xs : List (M.base.Γ M.base.k₁)) (a : Nat) (cfg : BitOracleFinite.Cfg M),
      cfg.l = some (.inl (!(a % 2 == 1))) → cfg.stk none = [] → cfg.stk (some M.base.k₁) = xs →
      ∃ d : BitOracleFinite.Cfg M,
        TraceWithin ((lowBit M).step O) (lowBit M).queryAt cfg d (xs.length + 1) [] ∧
        d.l = none ∧ d.stk none = [((xs.map M.outputAlphabet).foldl digit a % 2 == 1)] := by
    intro xs; induction xs with
    | nil =>
      intro a ⟨l, v, w⟩ hl hout hrem
      dsimp only at hl hout hrem; subst hl
      let d := TM2.stepAux (program M (.inl (!(a % 2 == 1)))) v w
      have hst : (lowBit M).step O ⟨some (.inl (!(a % 2 == 1))), v, w⟩ = some d := rfl
      refine ⟨d, ⟨1, le_rfl, Trace.next hst (Trace.refl d)⟩, ?_⟩
      simp [d, program, TM2.stepAux, hout, hrem]
    | cons x xs ih =>
      intro a ⟨l, v, w⟩ hl hout hrem
      dsimp only at hl hout hrem; subst hl
      let d := TM2.stepAux (program M (.inl (!(a % 2 == 1)))) v w
      have hlab : d.l = some (.inl (!(digit a (M.outputAlphabet x) % 2 == 1))) := by
        cases ex : M.outputAlphabet x <;> simp [d, program, TM2.stepAux, hrem, digit, Nat.add_mod, ex]
      have hemp : d.stk none = [] := by simp [d, program, TM2.stepAux, hrem, Function.update, hout]
      have hrest : d.stk (some M.base.k₁) = xs := by simp [d, program, TM2.stepAux, hrem]
      obtain ⟨last, tlast, stop, val⟩ := ih _ d hlab hemp hrest
      have hst : (lowBit M).step O ⟨some (.inl (!(a % 2 == 1))), v, w⟩ = some d := rfl
      obtain ⟨n1, hn1, tr1⟩ := tlast
      exact ⟨last, ⟨n1 + 1, by simp only [List.length_cons]; omega, Trace.next hst tr1⟩, stop, val⟩
  have hlab0 : (BitOracleFinite.image M c).l = some (.inl (!(0 % 2 == 1))) := by
    unfold BitOracleFinite.image; rw [halt]; rfl
  obtain ⟨d, tlast, stop, val⟩ := scanSilent (c.stk M.base.k₁) 0 (BitOracleFinite.image M c) hlab0 rfl rfl
  have full := core.follow tlast
  rw [List.append_nil] at full
  let := M.base.kDecidableEq
  have hlen : (beforeInput word tape).length = 2 * word.length + 1 + coins.eval word.length := by
    simp [beforeInput, frame, unary_length]; omega
  have hsz : ((initial M (beforeInput word tape)).stk M.base.k₁).length ≤ (beforeInput word tape).length := by
    by_cases e : M.base.k₁ = M.base.k₀
    · rw [e, initial, BitMachineCompose.init_at, List.length_map]
    · simp [initial, BitMachineCompose.init_else M.base _ e]
  have hbd := (BitOracleRepeat.work_size M O tr.to_run M.base.k₁).trans (Nat.add_le_add_right hsz _)
  rw [hlen] at hbd
  refine ⟨d, full.widen ?_, stop, ?_⟩
  · simp only [lowTime, eval_add, eval_mul, eval_C, eval_X]; omega
  · change (d.stk none).map id = _; rw [List.map_id, val]; rfl

theorem eventually_exact_np_batch_implies_parity_batch
    (h : EventuallyExactNPBatch TodaCountLift.exactCount) : InBPPNPBatch parityLanguage := by
  apply eventually_batch_np_iff.mp
  obtain ⟨O, hO, cut, M, coins, time, works⟩ := h
  refine ⟨O, hO, cut, lowBit M, coins, lowTime M coins time, fun w hw => ?_⟩
  obtain ⟨qs, out, run, err⟩ := works w hw
  refine ⟨qs, fun A t => decode (out A t) % 2 == 1,
    fun A t => lowBit_traced M A coins time w t (out A t) (qs t) (run A t), ?_⟩
  refine (Nat.mul_le_mul_left 3 (eventCount_mono ?_)).trans err
  intro t bad ok
  exact bad ((congrArg (fun n : Nat => n % 2 == 1) ok).trans (count_to_parity w))

theorem exact_count_eq_raw : TodaCountLift.exactCount = rawParityWitnessCount := by
  funext w
  cases hq : readParityCircuit w with
  | none =>
    rw [raw_parity_witness_count_invalid hq]
    simp [TodaCountLift.exactCount, hq]
  | some q =>
    rw [raw_parity_witness_count_of_read hq]
    simp [TodaCountLift.exactCount, hq, Transcript]

theorem exact_count_in_sharp_p : InSharpP TodaCountLift.exactCount :=
  exact_count_eq_raw ▸ NegativeRaw.raw_sharp

theorem parity_in_p_sharp_p : InPSharpP parityLanguage := by
  obtain ⟨width, fit⟩ := CountAccess.width_exists exact_count_in_sharp_p
  obtain ⟨G, hG⟩ := Writes.fixed (id : List Bool → List Bool) []
  let A := timedGenerator G
  let M := TodaVote.Output.machine A.tm A.inputAlphabet
  let p : Polynomial Nat := X + (1 + G.clock + (width + 1 + 1))
  refine ⟨TodaCountLift.exactCount, exact_count_in_sharp_p, M, p, fun w => ?_⟩
  let marks := (G.generate w).map A.outputAlphabet.symm
  obtain ⟨d, r, halt, out⟩ := TodaVote.Output.trace A.tm A.inputAlphabet
    (CountAccess.reply TodaCountLift.exactCount) w marks (G.clock.eval w.length) (A.outputsFun w)
  have hml : marks.length = 0 := by
    unfold marks
    rw [List.length_map, show G.generate w = [] from hG w]
    rfl
  have hsize := CountAccess.reply_length fit w
  have hdec : decode (CountAccess.reply TodaCountLift.exactCount w) = TodaCountLift.exactCount w :=
    decode_count _ _ (Nat.size_le.mp le_rfl)
  have hbit : TodaVote.read (TodaCountLift.exactCount w) 0 = characteristic parityLanguage w := by
    rw [TodaVote.read, Nat.testBit_zero, ← count_to_parity]
    rcases Nat.mod_two_eq_zero_or_one (TodaCountLift.exactCount w) with hm | hm <;> simp [hm]
  rw [hdec, hml, hbit] at out
  refine ⟨d, [w], r.widen ?_, by simp [p], halt, (List.map_id _).trans out⟩
  simp only [p, eval_add, eval_X, eval_one, hml]; omega

end BatchAndExact

section H2Equalities

theorem zpp_np_eq_restart_sat : InZPPNP = RestartSAT :=
  funext fun _ => propext zpp_np_iff_restart_sat

theorem h2_collapse_of_lower (h : InBPPNPBatch parityLanguage)
    (lower : ∀ L, InPH L → InSigmaTwo L) : H2Collapse := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := second_restart h lower
  exact ⟨e1, e2, e3.trans zpp_np_eq_restart_sat.symm, zpp_np_eq_restart_sat, e4, e5⟩

/-- Main H2 equality chain (`§11.2.4–11.2.5`): from single-batch parity and the
explicit Arvind–Köbler `NPMV/poly` lowness hypothesis, collapse
`PH = Σ₂^p = Π₂^p = ZPP^NP = RestartSAT = BPP^NP_∥ = BPP^NP`. -/
theorem h2_collapse (hak : ArvindKoblerNPMVLowness) (h : InBPPNPBatch parityLanguage) :
    H2Collapse :=
  h2_collapse_of_lower h (arvind_kobler_implies_parity_ph_sigma_two hak h)

theorem h2_collapse_eventual_sat (hak : ArvindKoblerNPMVLowness)
    (h : BitOracleFinite.EventuallyBatch parityLanguage) : H2Collapse :=
  h2_collapse hak (batch_np_iff_sat.mpr ((BitOracleFinite.batch_iff _).mp h))

theorem h2_collapse_eventual_np (hak : ArvindKoblerNPMVLowness)
    (h : EventuallyBatchNP parityLanguage) : H2Collapse :=
  h2_collapse hak (eventually_batch_np_iff.mp h)

/-- Unconditional H2 collapse under `InNPSVPoly parityLanguage` (via AK02 Theorem 20). -/
theorem h2_collapse_npsv (h : InBPPNPBatch parityLanguage) (hn : InNPSVPoly parityLanguage) :
    H2Collapse := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := parity_npsv_collapse h hn
  exact ⟨e1, e2, e3.trans zpp_np_eq_restart_sat.symm, zpp_np_eq_restart_sat, e4, e5⟩

/-- Unconditional H2 collapse under `InNPMVtPoly parityLanguage` (via AK02 Theorem 16). -/
theorem h2_collapse_npmvt (h : InBPPNPBatch parityLanguage) (hn : InNPMVtPoly parityLanguage) :
    H2Collapse := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := parity_npmvt_collapse h hn
  exact ⟨e1, e2, e3.trans zpp_np_eq_restart_sat.symm, zpp_np_eq_restart_sat, e4, e5⟩

/-- Unconditional structural consequences of single-batch parity without assuming
`ArvindKoblerNPMVLowness`. -/
theorem h2_collapse_unconditional_third (h : InBPPNPBatch parityLanguage) :
    InPH = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP ∧ InBPPNP = InSigmaThree ∧
      InSigmaThree = InPiThree ∧ (∀ L, InPH L → InThetaThree L) := by
  obtain ⟨e1, e2⟩ := batch_equalities h
  obtain ⟨_, e3, e4⟩ := h1_all_lengths (batch_upper h)
  exact ⟨e1, e2, e3, e4, fun _ => ph_in_theta_three h⟩

/-- `§11.3` exact counting branch: eventual single-batch exact counting plus
`ArvindKoblerNPMVLowness` yields the full zero-error equality chain. -/
theorem h2_exact_counting_batch (hak : ArvindKoblerNPMVLowness)
    (h : EventuallyExactNPBatch TodaCountLift.exactCount) : H2ExactCollapse :=
  ⟨h1_count_equality (eventually_exact_np_batch_implies_eventually_exact h),
   h2_collapse hak (eventually_exact_np_batch_implies_parity_batch h)⟩

theorem h2_exact_counting_all (hak : ArvindKoblerNPMVLowness)
    (h : InExactNPBatch TodaCountLift.exactCount) : H2ExactCollapse :=
  h2_exact_counting_batch hak (in_exact_np_batch_eventually h)

theorem h2_exact_counting_pair (hak : ArvindKoblerNPMVLowness)
    (hex : EventuallyExactNP TodaCountLift.exactCount)
    (hbat : InBPPNPBatch parityLanguage) : H2ExactCollapse :=
  ⟨h1_count_equality hex, h2_collapse hak hbat⟩

/-- `§11.3` MAR25-style conditional collapse: `P^{#P} = BPP^{NP}_∥` together with
`ArvindKoblerNPMVLowness` gives the full zero-error equality chain. -/
theorem h2_exact_counting_mar25 (hak : ArvindKoblerNPMVLowness)
    (h : InPSharpP = InBPPNPBatch) : H2ExactCollapse := by
  have hb : InBPPNPBatch parityLanguage := h ▸ parity_in_p_sharp_p
  have hc := h2_collapse hak hb
  have ⟨e1, e2, e3, e4, e5, _⟩ := hc
  exact ⟨h.trans (e5.symm.trans (e4.symm.trans (e3.symm.trans (e2.symm.trans e1.symm)))), hc⟩

theorem h2_exact_counting_batch_npsv (h : EventuallyExactNPBatch TodaCountLift.exactCount)
    (hn : InNPSVPoly parityLanguage) : H2ExactCollapse :=
  ⟨h1_count_equality (eventually_exact_np_batch_implies_eventually_exact h),
   h2_collapse_npsv (eventually_exact_np_batch_implies_parity_batch h) hn⟩

theorem h2_exact_counting_batch_npmvt (h : EventuallyExactNPBatch TodaCountLift.exactCount)
    (hn : InNPMVtPoly parityLanguage) : H2ExactCollapse :=
  ⟨h1_count_equality (eventually_exact_np_batch_implies_eventually_exact h),
   h2_collapse_npmvt (eventually_exact_np_batch_implies_parity_batch h) hn⟩

theorem h2_exact_collapse_chain (h : H2ExactCollapse) :
    InPSharpP = InPH ∧ InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo ∧
      InPiTwo = InZPPNP ∧ InZPPNP = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := h
  exact ⟨e0, e1, e2, e3, e4.trans e5, e6⟩

end H2Equalities

section RelativizedCounting

theorem sharp_p_rel_width {O : List Bool → Prop} {f : List Bool → Nat}
    (h : InSharpPRel O f) : ∃ p : Polynomial Nat, ∀ w, f w < 2 ^ p.eval w.length := by
  obtain ⟨M, witness, time, works⟩ := h
  refine ⟨witness + 1, fun w => ?_⟩
  rw [(works w).2, eval_add, eval_one, pow_succ]
  have hle : eventCount (Transcript (witness.eval w.length))
      (fun y => Returns M (characteristic O) (beforeInput w y) [true] (time.eval w.length)) ≤
      Fintype.card (Transcript (witness.eval w.length)) := Finset.card_le_univ _
  have hcard : Fintype.card (Transcript (witness.eval w.length)) = 2 ^ witness.eval w.length := by
    simp [Transcript]
  have hpos : 0 < 2 ^ witness.eval w.length := by positivity
  omega

/-- Every `#P` function belongs to `#P^O` for every oracle `O`. -/
theorem sharp_p_subset_sharp_p_rel {f : List Bool → Nat} (hf : InSharpP f)
    (O : List Bool → Prop) : InSharpPRel O f := by
  obtain ⟨CG, hC⟩ := count_reduction hf
  let B := BitMachineCompose.sizeBound (timedGenerator CG)
  have hle (w : List Bool) : (CG.generate w).length ≤ B.eval w.length :=
    BitMachineCompose.output_length (timedGenerator CG) w
  let Dom := Σ w : List Bool, Transcript (B.eval w.length)
  let src (a : Dom) := beforeInput a.1 a.2
  obtain ⟨hw, hy⟩ := read_frame (s := src) (w := Sigma.fst) (r := fun a => List.ofFn a.2) (Writes.input src)
  have hcw : Writes src (fun a => CG.generate a.1) := hw.map (g := CG.generate) ⟨CG, rfl⟩
  have hraw : Tests src (fun a => rawParityWitness (CG.generate a.1) (RawPorts.fit (CG.generate a.1).length (List.ofFn a.2))) :=
    RawPorts.check (x := fun a : Dom => RawPorts.fit (CG.generate a.1).length (List.ofFn a.2)) hcw
      (RawPorts.fit_writer hy hcw.length)
  let rem (a : Dom) := B.eval a.1.length - (CG.generate a.1).length
  have hrem : Counts src rem := (hw.length.eval B).sub hcw.length
  have hlt (w : List Bool) (j : Nat) (hj : j < B.eval w.length - (CG.generate w).length) :
      (CG.generate w).length + j < B.eval w.length := by have := hle w; omega
  let idx (z : Rows rem) : Fin (B.eval z.1.1.length) :=
    ⟨(CG.generate z.1.1).length + z.2.val, hlt z.1.1 z.2.val z.2.isLt⟩
  have hzero : Tests src (fun a => (List.ofFn fun i : Fin (rem a) =>
      !(a.2 (idx ⟨a, i⟩))).all id) := by
    refine Tests.allBits hrem (fun a i => !(a.2 (idx ⟨a, i⟩))) ?_
    have hidx : Counts (rowInput src rem) (fun z => (idx z).val) :=
      (hcw.length.row rem).add (Counts.column src rem)
    exact (Tests.digit (hy.row rem) idx hidx).not
  obtain ⟨V, hV⟩ := hraw.and hzero
  let lenPoly : Polynomial Nat := C 2 * X + 1 + B
  refine ⟨AdaptiveBit.ordinary V, B, V.clock.comp lenPoly, fun w => ?_⟩
  have hrun (y : Transcript (B.eval w.length)) :
      Returns (AdaptiveBit.ordinary V) (characteristic O) (beforeInput w y)
        [rawParityWitness (CG.generate w) (RawPorts.fit (CG.generate w).length (List.ofFn y)) &&
          (List.ofFn fun i : Fin (rem ⟨w, y⟩) =>
            !(y (idx ⟨⟨w, y⟩, i⟩))).all id]
        ((V.clock.comp lenPoly).eval w.length) := by
    have r := AdaptiveBit.ordinary_run V (characteristic O) (beforeInput w y)
    have hl : (beforeInput w y).length = lenPoly.eval w.length := by
      simp [beforeInput, frame, unary_length, lenPoly]; omega
    rw [hV ⟨w, y⟩, hl, ← eval_comp] at r
    exact r
  refine ⟨fun y => ⟨_, hrun y⟩, ?_⟩
  have hret_iff (y : Transcript (B.eval w.length)) :
      Returns (AdaptiveBit.ordinary V) (characteristic O) (beforeInput w y) [true] ((V.clock.comp lenPoly).eval w.length) ↔
        rawParityWitness (CG.generate w) (RawPorts.fit (CG.generate w).length (List.ofFn y)) = true ∧
        ∀ i : Fin (rem ⟨w, y⟩), y (idx ⟨⟨w, y⟩, i⟩) = false := by
    constructor
    · intro hr
      have eq := returns_unique hr (hrun y)
      simp only [List.cons.injEq, and_true] at eq
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp eq.symm
      refine ⟨h1, fun i => ?_⟩
      have hi := (List.all_eq_true.mp h2) _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      simpa using hi
    · rintro ⟨h1, h2⟩
      have ha : (List.ofFn fun i : Fin (rem ⟨w, y⟩) =>
          !(y (idx ⟨⟨w, y⟩, i⟩))).all id = true := by
        rw [List.all_eq_true]; intro b hb; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb; simp [h2 i]
      have r := hrun y; rw [h1, ha, Bool.and_self] at r; exact r
  have hcard_eq : ∀ (P0 : (Fin (CG.generate w).length → Bool) → Bool),
      eventCount (Fin (CG.generate w).length → Bool) (fun x => P0 x = true) =
        eventCount (Transcript (B.eval w.length)) (fun y =>
          P0 (RawPorts.fit (CG.generate w).length (List.ofFn y)) = true ∧
          ∀ i : Fin (rem ⟨w, y⟩), y (idx ⟨⟨w, y⟩, i⟩) = false) := by
    intro P0
    rw [eventCount_card, eventCount_card]
    refine Nat.card_congr
      { toFun := fun x => ⟨fun i => if hi : i.val < (CG.generate w).length then x.1 ⟨i.val, hi⟩ else false, ?_, ?_⟩
        invFun := fun y => ⟨RawPorts.fit (CG.generate w).length (List.ofFn y.1), y.2.1⟩
        left_inv := fun x => Subtype.ext (funext fun i => by simp [RawPorts.fit, i.isLt, i.isLt.trans_le (hle w)])
        right_inv := fun y => Subtype.ext (funext fun i => by
          by_cases hi : i.val < (CG.generate w).length
          · simp [hi, RawPorts.fit, i.isLt]
          · simp only [hi, dite_false]
            have hsub : i.val - (CG.generate w).length < rem ⟨w, y.1⟩ := by have := i.isLt; dsimp only [rem]; omega
            have hz := y.2.2 ⟨i.val - (CG.generate w).length, hsub⟩
            have heq : idx ⟨⟨w, y.1⟩, ⟨i.val - (CG.generate w).length, hsub⟩⟩ = i :=
              Fin.ext (by dsimp only [idx]; omega)
            rw [heq] at hz; exact hz.symm) }
    · refine Eq.trans (congrArg P0 (funext fun i => by simp [RawPorts.fit, i.isLt, i.isLt.trans_le (hle w)])) x.2
    · intro i; simp [idx, Nat.not_lt.mpr (Nat.le_add_right _ _)]
  rw [← hC w, show TodaCountLift.exactCount (CG.generate w) = rawParityWitnessCount (CG.generate w) from
      congrFun exact_count_eq_raw (CG.generate w), rawParityWitnessCount,
    show eventCount _ (fun y => Returns _ _ _ _ _) =
      eventCount _ (fun y => rawParityWitness (CG.generate w) (RawPorts.fit (CG.generate w).length (List.ofFn y)) = true ∧
        ∀ i : Fin (rem ⟨w, y⟩), y (idx ⟨⟨w, y⟩, i⟩) = false) from
      congrArg (eventCount _) (funext fun y => propext (hret_iff y))]
  exact hcard_eq (rawParityWitness (CG.generate w))

/-- Bit access relative to any oracle `A` whenever `f` is eventually computed
exactly in `FBP^A`. -/
theorem eventually_exact_with_bit {A : List Bool → Prop} {f : List Bool → Nat}
    (h : EventuallyExactWith A f) : RandomizedWith A (CountAccess.bit f) := by
  obtain ⟨cut, M, c, t, works⟩ := h
  choose out run err using fun q => works (CountAccess.source cut q) (CountAccess.range_source cut q).1
  let fb (q : List Bool) : Bool :=
    if (CountAccess.argument q).length < cut then (f (CountAccess.argument q)).testBit (CountAccess.index q) else false
  let prep (a : CountAccess.Inputs cut c) :=
    CountDigit.packet (CountAccess.index a.1) (CountAccess.data cut c a) (CountAccess.use cut a.1) (fb a.1)
  have hprep : Writes (CountAccess.original cut c) prep := by
    let s := CountAccess.original cut c
    obtain ⟨hq, ht⟩ := read_frame (s := s) (w := fun a => a.1) (r := fun a => List.ofFn a.2) (Writes.input s)
    obtain ⟨hi, hw⟩ := CountAccess.read hq
    have hc := Counts.constant s cut
    have raw : Writes s (fun a => CountAccess.source cut a.1) :=
      (Writes.branch (hw.length.lt hc) hc hw).eq fun a => by simp only [CountAccess.source, decide_eq_true_eq]
    have tape : Writes s (fun a => List.ofFn (padCoinPrefix (CountAccess.enough cut c a.1) a.2)) :=
      (ht.take (raw.length.eval c)).eq fun a => by
        obtain ⟨r, hr⟩ := RandomQuery.split_reserved (CountAccess.enough cut c a.1) a.2
        rw [hr]; exact List.take_left' List.length_ofFn
    have body : Writes s (CountAccess.data cut c) := (raw.length.unary.append raw).append tape
    have table : Tests s (fun a => fb a.1) := hw.lookup_digit hi cut f
    exact table.append ((hc.le hw.length).append (hi.unary.append body))
  let xs (a : CountAccess.Inputs cut c) := out a.1 (padCoinPrefix (CountAccess.enough cut c a.1) a.2)
  let ans (a : CountAccess.Inputs cut c) :=
    fb a.1 || (CountAccess.use cut a.1 && (decode (xs a)).testBit (CountAccess.index a.1))
  have len (a : CountAccess.Inputs cut c) :
      (CountAccess.original cut c a).length = (X + 1 + X + CountAccess.coins cut c : Polynomial Nat).eval a.1.length := by
    simp only [CountAccess.original, beforeInput, frame, List.length_append, unary_length, List.length_ofFn,
      eval_add, eval_X, eval_one]
  have comp (a : CountAccess.Inputs cut c) : Returns (CountDigit.dispatch M) (characteristic A)
      (prep a) [ans a] ((CountAccess.cost cut c t M).eval a.1.length) := by
    refine (CountDigit.dispatch_run M (characteristic A) (CountAccess.index a.1)
      (CountAccess.use cut a.1) (fb a.1) (run a.1 (padCoinPrefix (CountAccess.enough cut c a.1) a.2))).weaken ?_
    have hi := CountAccess.index_le a.1
    have m := (CountAccess.range_source cut a.1).2
    have ht : t.eval (CountAccess.source cut a.1).length ≤ t.eval ((CountAccess.cap cut).eval a.1.length) :=
      nat_polynomial_eval_monotone t m
    have hp := CountAccess.enough cut c a.1
    have mul := Nat.mul_le_mul_right (BitOracleRepeat.growth M) ht
    simp only [beforeInput, frame, List.length_append, unary_length, List.length_ofFn,
      CountAccess.cost, eval_add, eval_comp, eval_mul, eval_C, eval_X, eval_one, eval_ofNat]
    omega
  obtain ⟨B, clock, hB⟩ := hprep.thenOracle (n := fun a => a.1.length) (z := fun a => [ans a]) _ _ len comp
  refine ⟨B, CountAccess.coins cut c, clock, fun q => ⟨fun r => ans ⟨q, r⟩, fun r => hB ⟨q, r⟩, ?_⟩⟩
  have padded := RandomQuery.prefix_bound (CountAccess.enough cut c q) _ 3 (err q)
  refine (Nat.mul_le_mul_left 3 (eventCount_mono ?_)).trans padded
  intro r bad ok
  apply bad
  rw [CountAccess.bit_eq]; dsimp only [ans]; rw [ok]
  by_cases small : (CountAccess.argument q).length < cut
  · simp [fb, CountAccess.use, small, Nat.not_le_of_lt small]
  · simp [fb, CountAccess.use, CountAccess.source, small, Nat.le_of_not_gt small]

theorem eventually_exact_np_bit {f : List Bool → Nat} (h : EventuallyExactNP f) :
    InBPPNP (CountAccess.bit f) := by
  obtain ⟨O, hO, rest⟩ := h
  exact ⟨O, hO, eventually_exact_with_bit rest⟩

theorem relativized_bpp_amplify {A K : List Bool → Prop} (h : RandomizedWith A K)
    (budget : Polynomial Nat) (pos : ∀ n, 0 < budget.eval n) :
    ∃ (M : Machine) (coins time : Polynomial Nat), ∀ w : List Bool,
      ∃ out : Transcript (coins.eval w.length) → Bool,
        (∀ t, Returns M (characteristic A) (beforeInput w t) [out t] (time.eval w.length)) ∧
        budget.eval w.length * eventCount (Transcript (coins.eval w.length))
          (fun t => out t ≠ characteristic K w) ≤ Fintype.card (Transcript (coins.eval w.length)) := by
  obtain ⟨M, p, time, hM⟩ := h
  let r : Polynomial Nat := C 2 * (C 8 * budget)
  refine ⟨BitOracleRepeat.machine M p r, r * p, BitOracleRepeat.clock M p r time, fun word => ?_⟩
  obtain ⟨out, ran, err⟩ := hM word
  rw [eval_mul]
  refine ⟨fun tape => BitOracleRepeat.majorityVote out (splitTapes tape),
    BitOracleRepeat.run_tape M p r (characteristic A) time word out ran, ?_⟩
  have hc : r.eval word.length = 2 * (8 * budget.eval word.length) := by simp [r]
  rw [hc]
  exact BitOracleRepeat.error_bound out _ _ (pos _) err

theorem relativized_bpp_preimage {A K : List Bool → Prop} (h : RandomizedWith A K) (G : Generator) :
    RandomizedWith A (fun q => K (G.generate q)) := by
  obtain ⟨M, c, t, works⟩ := h
  let B := BitMachineCompose.sizeBound (timedGenerator G)
  have hB (q : List Bool) : (G.generate q).length ≤ B.eval q.length :=
    BitMachineCompose.output_length (timedGenerator G) q
  let c' := c.comp B
  have hen (q : List Bool) : c.eval (G.generate q).length ≤ c'.eval q.length := by
    dsimp only [c']; rw [eval_comp]; exact nat_polynomial_eval_monotone c (hB q)
  let Dom := Σ q : List Bool, Transcript (c'.eval q.length)
  let src (a : Dom) := beforeInput a.1 a.2
  obtain ⟨hq, hr⟩ := read_frame (s := src) (w := Sigma.fst) (r := fun a => List.ofFn a.2) (Writes.input src)
  have hg : Writes src (fun a => G.generate a.1) := hq.map (g := G.generate) ⟨G, rfl⟩
  have htape : Writes src (fun a => List.ofFn (padCoinPrefix (hen a.1) a.2)) :=
    (hr.take (hg.length.eval c)).eq fun a => by
      obtain ⟨r, hsp⟩ := RandomQuery.split_reserved (hen a.1) a.2
      rw [hsp]; exact List.take_left' List.length_ofFn
  have hprep : Writes src (fun a => beforeInput (G.generate a.1) (padCoinPrefix (hen a.1) a.2)) :=
    (hg.length.unary.append hg).append htape
  choose out run err using fun q => works (G.generate q)
  have len (a : Dom) : (src a).length = (X + 1 + X + c' : Polynomial Nat).eval a.1.length := by
    simp [src, beforeInput, frame, unary_length]; omega
  have hrun (a : Dom) : Returns M (characteristic A)
      (beforeInput (G.generate a.1) (padCoinPrefix (hen a.1) a.2))
      [out a.1 (padCoinPrefix (hen a.1) a.2)] ((t.comp B).eval a.1.length) := by
    refine (run a.1 _).weaken ?_
    rw [eval_comp]; exact nat_polynomial_eval_monotone t (hB a.1)
  obtain ⟨N, p, hN⟩ := hprep.thenOracle (n := fun a : Dom => a.1.length)
    (z := fun a : Dom => [out a.1 (padCoinPrefix (hen a.1) a.2)])
    (X + 1 + X + c') (t.comp B) len hrun
  refine ⟨N, c', p, fun q => ⟨fun r => out q (padCoinPrefix (hen q) r), fun r => hN ⟨q, r⟩,
    RandomQuery.prefix_bound (hen q) _ 3 (err q)⟩⟩

theorem relativized_bpp_combine {A L : List Bool → Prop} (h : RandomizedWith A L)
    {g : List Bool → Bool} (hg : Tests id g) (F : Bool → Bool → Bool) :
    RandomizedWith A (fun w => F (g w) (characteristic L w) = true) := by
  obtain ⟨M, c, t, works⟩ := h
  choose out run err using works
  let T := Σ w : List Bool, Transcript (c.eval w.length)
  let src := fun a : T => beforeInput a.1 a.2
  have hw := (read_frame (s := src) (w := fun a => a.1) (r := fun a => List.ofFn a.2)
    (Writes.input src)).1
  have head : Writes src (fun a => [g a.1]) := hw.after (hg.reindex (fun a : T => a.1))
  let pred := fun x y => some (F x y)
  let ans := fun a : T => F (g a.1) (out a.1 a.2)
  have len (a : T) : (src a).length = (X + 1 + X + c : Polynomial Nat).eval a.1.length := by
    simp [src, beforeInput, frame, unary_length]; omega
  have time (a : T) : Returns (BitOracleTag.machine M pred) (characteristic A)
      (g a.1 :: src a) [ans a] ((t + 2).eval a.1.length) := by
    rw [eval_add, eval_ofNat]
    exact BitOracleTag.run M pred (g a.1) (characteristic A) (r := out a.1 a.2) (run a.1 a.2)
  obtain ⟨N, p, hr⟩ := (head.append (Writes.input src)).thenOracle (n := fun a => a.1.length)
    (z := fun a => [ans a]) _ _ len time
  refine ⟨N, c, p, fun w => ⟨fun r => ans ⟨w, r⟩, fun r => hr ⟨w, r⟩, ?_⟩⟩
  refine (Nat.mul_le_mul_left _ (eventCount_mono ?_)).trans (err w)
  intro r bad ok
  apply bad
  refine (congrArg (F (g w)) ok).trans ?_
  exact Bool.eq_iff_iff.mpr (@decide_eq_true_iff _ (Classical.propDecidable _)).symm

private theorem loop_timed_rel (P : Tester) (R : PrefixSearch.Task) (H : Generator)
    (O : List Bool → Bool)
    (hp : ∀ (q : List Bool) (t : Transcript (P.coins.eval q.length)),
      BitOracleRepeat.DecidesOn P.machine O (beforeInput q t) (P.time.eval q.length) (P.out q t)) :
    ∃ (B : Machine) (time : Polynomial Nat), ∀ w (t : Transcript (P.coins.eval (R.size w))),
      Returns B O (beforeInput w t) (H.generate (Loop.output P R w t)) (time.eval w.length) := by
  obtain ⟨g, hg⟩ := Loop.prepare_writer P R
  let M := Loop.joined g (Loop.machine P.machine)
  let outSz := Loop.reqSize R + 1 + Loop.reqSize R
  let T := Loop.combined P R g + H.clock.comp outSz + 2 * outSz + 4
  have hcall (w : List Bool) (t : Transcript (P.coins.eval (R.size w)))
      (k : Nat) (s : List Bool) (e : k + 1 + s.length = R.width w) :
      BitOracleRepeat.DecidesOn P.machine O (Loop.header R w ++ (unary k ++ (s ++ List.ofFn t)))
        (P.time.eval (R.size w)) (P.oracle (n := R.size w) t (PrefixSearch.Task.request w k s)) := by
    have len : (PrefixSearch.Task.request w k s).length = R.size w := by
      simp only [PrefixSearch.Task.request, frame, List.length_append, unary_length, PrefixSearch.Task.size, e]
    have raw : beforeInput (PrefixSearch.Task.request w k s) t =
        Loop.header R w ++ (unary k ++ (s ++ List.ofFn t)) := by
      unfold beforeInput frame; rw [len]
      simp only [PrefixSearch.Task.request, frame, Loop.header, List.append_assoc]
    rw [← raw]
    have hq_call : ∀ (q : List Bool) {n : Nat} (eq : q.length = n) (u : Transcript (P.coins.eval n)),
        BitOracleRepeat.DecidesOn P.machine O (beforeInput q u) (P.time.eval n) (P.oracle (n := n) u q) := by
      intro q n eq u; subst eq; unfold Tester.oracle; rw [dite_eq_left rfl]; exact hp q u
    exact hq_call _ len t
  have hgrow (w : List Bool) (t : Transcript (P.coins.eval (R.size w))) :
      ∀ (k : Nat) (s : List Bool), k + s.length = R.width w →
        Loop.Runs P.machine O (Loop.ready P.machine (List.ofFn t) (Loop.header R w) k s)
          (Loop.ready P.machine (List.ofFn t) (Loop.header R w) 0
            ((PrefixSearch.Task.grow w k s).eval (P.oracle (n := R.size w) t)))
          (k * Loop.passTime P.machine (Loop.header R w).length (R.width w) (List.ofFn t).length (P.time.eval (R.size w))) := by
    intro k; induction k with
    | zero => intro s _; simp only [Nat.zero_mul]; exact Loop.refl P.machine O _
    | succ k ih =>
      intro s e
      have first := Loop.pass P.machine O (List.ofFn t) (Loop.header R w) k s _
        (P.oracle (n := R.size w) t (PrefixSearch.Task.request w k s)) (hcall w t k s e)
      rw [e] at first
      have rest := ih ((!P.oracle (n := R.size w) t (PrefixSearch.Task.request w k s)) :: s) (by simp; omega)
      simp only [Nat.succ_mul, Nat.add_comm (k * _)]
      exact BitOracleReplace.Segment.join first rest
  refine ⟨BitOracleSequence.sequence M (AdaptiveBit.ordinary H), T, fun w t => ?_⟩
  let a : Loop.Inputs P R := ⟨w, t⟩
  have hloop : BitOracleSequence.Clean (Loop.machine P.machine) O (Loop.formatted P R a)
      (Loop.output P R w t) (Loop.time P R w) := by
    let src := List.ofFn t
    let f := Loop.header R w
    let c := Loop.candidate P R w t
    have pa := Loop.prepare P.machine O f src (R.width w)
    have pb := hgrow w t (R.width w) [] rfl
    have pd := Loop.finish P.machine O f src c
    have len : c.length = R.width w := (R.tree_size w _).1
    have tape : src.length = P.coins.eval (R.size w) := List.length_ofFn
    have seq := BitOracleReplace.Segment.join (BitOracleReplace.Segment.join pa pb) pd
    have eq : Loop.done P.machine [] (f ++ c) =
        haltList (Loop.machine P.machine).base ((Loop.output P R w t).map (Loop.machine P.machine).outputAlphabet.symm) := by
      let := P.machine.base.kDecidableEq
      change _ = haltList (Loop.machine P.machine).base ((f ++ c).map id)
      rw [List.map_id_fun]; refine congrArg (TM2.Cfg.mk _ _) ?_
      funext j; rcases j with j | j
      · have z : (initial P.machine []).stk j = [] := by
          by_cases e : j = P.machine.base.k₀
          · subst e; simp [initial]
          · exact BitMachineCompose.init_else _ _ e
        exact z.trans (BitMachineCompose.halt_else (Loop.machine P.machine).base (f ++ c)
          (k := .inl j) (fun h => by cases h)).symm
      · cases j <;> rfl
    rw [eq] at seq
    refine BitOracleReplace.Segment.extend seq ?_
    change _ + _ * Loop.passTime P.machine f.length (R.width w) src.length _ +
      (src.length + 1 + (2 * c.length + f.length + 4)) ≤ _
    rw [len, tape]; exact le_rfl
  let A_g := timedGenerator g
  let c_end := haltList (Loop.machine P.machine).base
    ((Loop.output P R w t).map (Loop.machine P.machine).outputAlphabet.symm)
  obtain ⟨log, tr⟩ := TraceWithin.of_run (Loop.machine P.machine).queryAt hloop
  have hfront : TM2OutputsInTime A_g.tm ((Loop.original P R a).map A_g.inputAlphabet.symm)
      (some ((Loop.formatted P R a).map A_g.outputAlphabet.symm)) (g.clock.eval (Loop.original P R a).length) := by
    rw [← hg a]; exact A_g.outputsFun _
  have hpre := BitOraclePrecompose.precompose_trace (A := A_g.tm) (B := Loop.machine P.machine)
    (oracle := O) (input := A_g.inputAlphabet) (output := A_g.outputAlphabet)
    _ (Loop.formatted P R a) c_end rfl _ _ log hfront tr
  have hfin : BitOraclePrecompose.finished A_g.tm (Loop.machine P.machine) c_end =
      haltList M.base ((Loop.output P R w t).map M.outputAlphabet.symm) := by
    let := (Loop.machine P.machine).base.kDecidableEq
    refine congrArg (TM2.Cfg.mk _ _) ?_
    apply StackPhaseLink.place_agrees _ (fun _ _ e => Option.some.inj (Sum.inr.inj e))
    · intro k; by_cases e : k = (Loop.machine P.machine).base.k₁
      · subst e; exact (BitMachineCompose.halt_at M.base _).trans (BitMachineCompose.halt_at (Loop.machine P.machine).base _).symm
      · exact (BitMachineCompose.halt_else M.base _ (fun h => e (Option.some.inj (Sum.inr.inj h)))).trans
          (BitMachineCompose.halt_else (Loop.machine P.machine).base _ e).symm
    · intro k hk; refine (BitMachineCompose.halt_else M.base _ ?_).trans ?_
      · intro h; exact hk ⟨_, h.symm⟩
      · rcases k with k | (_ | k)
        · rfl
        · rfl
        · exact (hk ⟨k, rfl⟩).elim
  rw [hfin] at hpre
  have first : BitOracleSequence.Clean M O (Loop.original P R a) (Loop.output P R w t) ((Loop.combined P R g).eval w.length) := by
    rw [Loop.combined_eq P R g a]; exact hpre.to_run
  have sep : BitOracleSequence.Separate M := ⟨(fun h => by cases h), (fun h => by cases h)⟩
  have joined := BitOracleSequence.run M (AdaptiveBit.ordinary H) O sep first
    (AdaptiveBit.ordinary_run H O (Loop.output P R w t))
  have hsz : (Loop.output P R w t).length = outSz.eval w.length := by
    have len : (Loop.candidate P R w t).length = R.width w := (R.tree_size w _).1
    have eq : (frame w (Loop.candidate P R w t)).length = R.size w := by
      simp only [frame, List.length_append, unary_length, len, PrefixSearch.Task.size]
    rw [Loop.output_eq, frame, List.append_nil, List.length_append, unary_length, eq]
    simp only [outSz, eval_add, eval_one, Loop.req_eval]
  rw [hsz] at joined
  simp only [T, eval_add, eval_comp, eval_mul, eval_ofNat]
  exact joined

/-- Relativized closure `P^{BPP^A} ⊆ BPP^A` for an arbitrary oracle `A`. -/
theorem relativized_bpp_closed {A K L : List Bool → Prop} (hk : RandomizedWith A K)
    (M : Machine) (time : Polynomial Nat)
    (hm : ComputesIn M K time (fun w => [characteristic L w])) : RandomizedWith A L := by
  obtain ⟨⟨G, hG⟩, ⟨J, hJ⟩⟩ := AdaptiveBit.writers M
  let Q := fun q => K (G.generate q)
  let R : PrefixSearch.Task := ⟨time, fun w s => report M (AdaptiveBit.state M w s)⟩
  have pos (n : Nat) : 0 < (C 3 * (X + 1) : Polynomial Nat).eval n := by simp
  obtain ⟨MA, cA, tA, hA⟩ := relativized_bpp_amplify (relativized_bpp_preimage hk G) _ pos
  choose outA runA errA using hA
  let P : Tester := ⟨MA, cA, tA, outA⟩
  have acc : AdaptiveBit.Accurate P Q := fun q => by simpa [P] using errA q
  obtain ⟨B, clk, hB⟩ := loop_timed_rel P R J (characteristic A) runA
  refine ⟨B, P.randomBits R, clk, fun w => ?_⟩
  rw [Loop.coin_eval]
  refine ⟨fun t => report M (AdaptiveBit.state M w (Loop.candidate P R w t)), fun t => ?_, ?_⟩
  · have h := hB w t; rw [Loop.output_eq, hJ] at h; exact h
  · obtain ⟨d, ran, halt, out⟩ := hm w
    obtain ⟨_, n, le, log⟩ := TraceWithin.of_run M.queryAt ran
    have hf (k s) : characteristic Q (PrefixSearch.Task.request w k s) =
        characteristic K (query M (AdaptiveBit.state M w s)) := by
      change characteristic K (G.generate _) = _; rw [hG]
    have endEq : AdaptiveBit.state M w ((R.tree w).eval (characteristic Q)) = d :=
      AdaptiveBit.exact_trace M _ _ w hf log halt (R.width w) [] (Nat.le_succ_of_le le) rfl
    refine (Nat.mul_le_mul_left _ (eventCount_mono ?_)).trans (AdaptiveBit.error P Q acc R w)
    intro t wrong same; apply wrong
    change report M (AdaptiveBit.state M w (Loop.candidate P R w t)) = _
    rw [← same, endEq]; simp [report, out]

theorem relativized_stream_bpp {A : List Bool → Prop} {f : List Bool → Nat}
    (h : RandomizedWith A (CountAccess.bit f)) (p : Polynomial Nat) :
    RandomizedWith A (CountAccess.stream p f) := by
  have input := Writes.input (id : List Bool → List Bool)
  have tail : Writes id (fun q : List Bool => q.tail) :=
    (input.drop (Counts.constant _ 1)).eq fun q => by simp
  have htail : RandomizedWith A (fun q => CountAccess.bit f q.tail) := by
    obtain ⟨G, hG⟩ := tail
    have eq : (fun q => CountAccess.bit f q.tail) = fun q => CountAccess.bit f (G.generate q) :=
      funext fun q => congrArg (CountAccess.bit f) (hG q).symm
    rw [eq]; exact relativized_bpp_preimage h G
  obtain ⟨i, w⟩ := CountAccess.read tail
  let control := fun q : List Bool =>
    if q.headD false then decide (CountAccess.index q.tail < p.eval (CountAccess.argument q.tail).length) else false
  have hc : Tests id control :=
    (Writes.branch input.head (i.lt (w.length.eval p)) (Writes.fixed _ [false])).eq fun q => by
      cases e : q.headD false <;> simp only [control, id_eq, e] <;> simp
  have data := relativized_bpp_combine htail input.head.not Bool.and
  have both := relativized_bpp_combine data hc Bool.or
  have eq : CountAccess.stream p f = fun q =>
      (control q || characteristic (fun w => (!w.headD false && characteristic
        (fun v => CountAccess.bit f v.tail) w) = true) q) = true := by
    funext q; apply propext
    by_cases he : CountAccess.bit f q.tail <;> cases e : q.headD false <;>
      simp only [CountAccess.stream, control, e, characteristic] <;> simp [he]
  rw [eq]; exact both

/-- General relativized counting machine simulation: any polynomially bounded
counting function `f` eventually computed in `FBP^A` allows simulating every
adaptive string-valued counting machine `P^f` inside `BPP^A`. -/
theorem relativized_count_simulation {A L : List Bool → Prop} {f : List Bool → Nat}
    (hwidth : ∃ q : Polynomial Nat, ∀ w, f w < 2 ^ q.eval w.length)
    (hf : EventuallyExactWith A f)
    {M : BitValueOracleTime.Machine} {p : Polynomial Nat}
    (hm : CountAccess.Decides M f p L) : RandomizedWith A L := by
  obtain ⟨q, fits⟩ := hwidth
  obtain ⟨clock, run⟩ := CountReplay.compile M q f fits hm
  exact relativized_bpp_closed (relativized_stream_bpp (eventually_exact_with_bit hf) q) _ clock run

/-- Relativized counting simulation for any `f ∈ #P^O`. -/
theorem relativized_sharp_p_simulation {O A L : List Bool → Prop} {f : List Bool → Nat}
    (hsharp : InSharpPRel O f) (hf : EventuallyExactWith A f)
    {M : BitValueOracleTime.Machine} {p : Polynomial Nat}
    (hm : CountAccess.Decides M f p L) : RandomizedWith A L :=
  relativized_count_simulation (sharp_p_rel_width hsharp) hf hm

theorem sharp_p_any_exact_sim {L : List Bool → Prop} {f : List Bool → Nat}
    (hwidth : ∃ q : Polynomial Nat, ∀ w, f w < 2 ^ q.eval w.length)
    (hf : EventuallyExactNP f)
    {M : BitValueOracleTime.Machine} {p : Polynomial Nat}
    (hm : CountAccess.Decides M f p L) : InBPPNP L := by
  obtain ⟨A, hA, hfe⟩ := hf
  exact ⟨A, hA, relativized_count_simulation hwidth hfe hm⟩

theorem sharp_p_any_exact_ph {L : List Bool → Prop} {f : List Bool → Nat}
    (hwidth : ∃ q : Polynomial Nat, ∀ w, f w < 2 ^ q.eval w.length)
    (hf : EventuallyExactNP f)
    {M : BitValueOracleTime.Machine} {p : Polynomial Nat}
    (hm : CountAccess.Decides M f p L) : InPH L :=
  sat_bpp_in_ph (bpp_np_iff_sat.mp (sharp_p_any_exact_sim hwidth hf hm))

theorem sharp_p_any_exact_zpp {L : List Bool → Prop} {f : List Bool → Nat}
    (heq : InPH = InZPPNP)
    (hwidth : ∃ q : Polynomial Nat, ∀ w, f w < 2 ^ q.eval w.length)
    (hf : EventuallyExactNP f)
    {M : BitValueOracleTime.Machine} {p : Polynomial Nat}
    (hm : CountAccess.Decides M f p L) : InZPPNP L :=
  heq ▸ sharp_p_any_exact_ph hwidth hf hm

theorem sharp_p_rel_exact_np_sim {O L : List Bool → Prop} {f : List Bool → Nat}
    (hsharp : InSharpPRel O f) (hf : EventuallyExactNP f)
    {M : BitValueOracleTime.Machine} {p : Polynomial Nat}
    (hm : CountAccess.Decides M f p L) : InBPPNP L :=
  sharp_p_any_exact_sim (sharp_p_rel_width hsharp) hf hm

/-- For every `f ∈ #P`, eventual exact binary computation in `FBP^{NP}` is
equivalent to eventual decision of the bit language `CountAccess.bit f` in `BPP^{NP}`. -/
theorem sharp_p_bit_equiv_exact {f : List Bool → Nat} (hf : InSharpP f) :
    EventuallyExactNP f ↔ EventuallyDecideNP (CountAccess.bit f) := by
  constructor
  · intro h
    obtain ⟨O, hO, M, c, t, works⟩ := eventually_exact_np_bit h
    exact ⟨O, hO, 0, M, c, t, fun w _ => works w⟩
  · rintro ⟨O, hO, cut, M, c, t, works⟩
    classical
    have hbpp : RandomizedWith O (CountAccess.bit f) := by
      have hex : EventuallyExactWith O (fun q => if CountAccess.bit f q then 1 else 0) := by
        refine ⟨cut, M, c, t, fun q hq => ?_⟩
        obtain ⟨out, run, err⟩ := works q hq
        refine ⟨fun r => [out r], run, (Nat.mul_le_mul_left 3 (eventCount_mono ?_)).trans err⟩
        intro r bad ok; apply bad
        cases e : out r <;> by_cases hbq : CountAccess.bit f q <;>
          simp [e, hbq, characteristic, decode] at ok ⊢
      have hb := eventually_exact_with_bit hex
      obtain ⟨G, hG⟩ := (Counts.constant (id : List Bool → List Bool) 0).unary.append (Writes.input id)
      have eq : CountAccess.bit f = fun q => CountAccess.bit (fun v => if CountAccess.bit f v then 1 else 0) (G.generate q) := by
        funext q; apply propext
        rw [show G.generate q = unary 0 ++ q from hG q]
        have hb0 : characteristic (CountAccess.bit (fun v => if CountAccess.bit f v then 1 else 0)) (unary 0 ++ q) =
            (if CountAccess.bit f q then 1 else 0).testBit 0 :=
          CountAccess.bit_query (fun v => if CountAccess.bit f v then 1 else 0) 0 q
        have hch : characteristic (CountAccess.bit (fun v => if CountAccess.bit f v then 1 else 0)) (unary 0 ++ q) = true ↔
            CountAccess.bit (fun v => if CountAccess.bit f v then 1 else 0) (unary 0 ++ q) :=
          @decide_eq_true_iff _ (Classical.propDecidable _)
        rw [← hch, hb0]
        by_cases hq : CountAccess.bit f q <;> simp [hq]
      rw [eq]; exact relativized_bpp_preimage hb G
    obtain ⟨p, fits⟩ := CountAccess.width_exists hf
    let R : PrefixSearch.Task := ⟨p, fun _ _ => false⟩
    have hreq_src : Writes (fun z : List Bool × List Bool => frame z.1 z.2)
        (fun z => unary (CountAccess.index z.2) ++ z.1) := by
      obtain ⟨hw, hr⟩ := read_frame (s := fun z : List Bool × List Bool => frame z.1 z.2)
        (w := Prod.fst) (r := Prod.snd) (Writes.input _)
      exact (CountAccess.read hr).1.unary.append hw
    obtain ⟨G, hG⟩ := hreq_src
    let Q (q : List Bool) := CountAccess.bit f (G.generate q)
    have pos (n : Nat) : 0 < (C 3 * (X + 1) : Polynomial Nat).eval n := by simp
    obtain ⟨MA, cA, tA, hA⟩ := relativized_bpp_amplify (relativized_bpp_preimage hbpp G) _ pos
    choose outA runA errA using hA
    let P : Tester := ⟨MA, cA, tA, outA⟩
    have acc : AdaptiveBit.Accurate P Q := fun q => by simpa [P] using errA q
    have hpost_src : Writes (fun z : List Bool × List Bool => frame (frame z.1 z.2) [])
        (fun z => z.2.reverse.map (!·)) := by
      obtain ⟨hp, _⟩ := read_frame (s := fun z : List Bool × List Bool => frame (frame z.1 z.2) [])
        (w := fun z => frame z.1 z.2) (r := fun _ => []) (Writes.input _)
      obtain ⟨_, hs⟩ := read_frame (w := Prod.fst) (r := Prod.snd) hp
      let n (z : List Bool × List Bool) := z.2.length
      have hrev := Writes.digits hs.length (fun z i => !(z.2.get ⟨n z - 1 - i.val, by have := i.isLt; dsimp [n]; omega⟩))
        (by
          have hbs : Writes _ (fun z : List Bool × List Bool => List.ofFn z.2.get) := hs.eq fun _ => by simp
          let idx (y : Rows n) : Fin (n y.1) := ⟨n y.1 - 1 - y.2.val, by have := y.2.isLt; omega⟩
          exact (Tests.digit (hbs.row n) idx (((hs.length.row n).sub (Counts.constant _ 1)).sub (Counts.column _ n))).not)
      exact hrev.eq fun z => by
        apply List.ext_getElem
        · simp
        · intro i hi _
          simp only [List.length_ofFn] at hi ⊢
          simp [List.getElem_reverse, n]
    obtain ⟨H, hH⟩ := hpost_src
    obtain ⟨B, clk, hB⟩ := loop_timed_rel P R H (characteristic O) runA
    refine ⟨O, hO, 0, B, P.randomBits R, clk, fun w _ => ?_⟩
    rw [Loop.coin_eval]
    refine ⟨fun r => H.generate (Loop.output P R w r), fun r => hB w r, ?_⟩
    refine (Nat.mul_le_mul_left 3 (eventCount_mono ?_)).trans (AdaptiveBit.error P Q acc R w)
    intro r bad same
    apply bad
    dsimp only
    rw [Loop.output_eq, ← same, hH (w, (R.tree w).eval (characteristic Q))]
    have hgrow_eq : ∀ (k : Nat) (s : List Bool),
        (PrefixSearch.Task.grow w k s).eval (characteristic Q) =
          (List.ofFn fun i : Fin k => !((f w).testBit i.val)) ++ s := by
      intro k; induction k with
      | zero => intro s; rfl
      | succ k ih =>
        intro s
        simp only [PrefixSearch.Task.grow, OracleDecision.eval, ih, List.ofFn_succ_last,
          List.append_assoc, List.singleton_append]
        congr 2; congr 1
        change characteristic (CountAccess.bit f) (G.generate (frame w (unary k ++ s))) = _
        rw [hG (w, unary k ++ s)]; dsimp only; rw [CountAccess.index_eq, CountAccess.bit_query]; rfl
    have htree : (R.tree w).eval (characteristic Q) =
        List.ofFn fun i : Fin (R.width w) => !((f w).testBit i.val) := by
      rw [PrefixSearch.Task.tree, hgrow_eq, List.append_nil]
    rw [htree]
    have hdec_bits : ∀ (k v : Nat),
        decode (List.ofFn fun i : Fin k => v.testBit i.val).reverse = v % 2 ^ k := by
      intro k; induction k with
      | zero => intro v; simp [decode, Nat.mod_one]
      | succ k ih =>
        intro v
        have hfn : (fun i : Fin k => v.testBit i.succ.val) = fun i : Fin k => (v / 2).testBit i.val := by
          funext i; exact Nat.testBit_succ v i.val
        rw [List.ofFn_succ, hfn, List.reverse_cons]
        simp only [decode, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change 2 * decode (List.ofFn fun i : Fin k => (v / 2).testBit i.val).reverse + (v.testBit 0).toNat = _
        have hq : v / 2 = 2 ^ k * (v / 2 / 2 ^ k) + v / 2 % 2 ^ k := (Nat.div_add_mod (v / 2) (2 ^ k)).symm
        have hv : v = (2 * (v / 2 % 2 ^ k) + v % 2) + 2 ^ (k + 1) * (v / 2 / 2 ^ k) := by
          have := Nat.div_add_mod v 2; rw [pow_succ']; linarith
        have hlt : 2 * (v / 2 % 2 ^ k) + v % 2 < 2 ^ (k + 1) := by
          have := Nat.mod_lt (v / 2) (Nat.two_pow_pos k); have := Nat.mod_lt v (by decide : 0 < 2)
          rw [pow_succ']; omega
        have hmod : v % 2 ^ (k + 1) = 2 * (v / 2 % 2 ^ k) + v % 2 := by
          conv_lhs => rw [hv]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        rw [ih, Nat.testBit_zero, hmod]
        rcases Nat.mod_two_eq_zero_or_one v with hm | hm <;> simp [hm]
    have hflip : ((List.ofFn fun i : Fin (R.width w) => !((f w).testBit i.val)).reverse.map (!·)) =
        (List.ofFn fun i : Fin (R.width w) => (f w).testBit i.val).reverse := by
      rw [List.map_reverse, List.map_ofFn]
      congr 2; funext i; exact Bool.not_not _
    dsimp only
    rw [hflip, hdec_bits]
    exact Nat.mod_eq_of_lt ((fits w).trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))

end RelativizedCounting

end NPOracle.H2Closure
