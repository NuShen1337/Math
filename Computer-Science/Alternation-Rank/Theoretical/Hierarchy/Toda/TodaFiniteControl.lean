import Theoretical.Hierarchy.Toda.TodaFiniteControlModel
import Theoretical.Machines.BitOracle.BitMachineComposeBridge

namespace NPOracle.TodaExistential.Timed.FiniteControl

open Turing StateTransition BitMachineCompose

variable {K Λ σ : Type} {Γ : K → Type} [Fintype σ] [DecidableEq K]
  {P : Finset (Sigma Γ)}

private theorem erase_update (t : (k : K) → List (Symbol P k)) (k : K) (x : List (Symbol P k)) :
    (fun j => (Function.update t k x j).map Subtype.val) =
    Function.update (fun j => (t j).map Subtype.val) k (x.map Subtype.val) := by
  funext j
  by_cases h : j = k
  · subst j
    simp
  · simp [h]

theorem encode_step (s : TM2.Stmt Γ Λ σ) (h : pushes s ⊆ P)
    (r : σ) (t : (k : K) → List (Symbol P k)) :
    erase (TM2.stepAux (encode P s h) r t) =
      TM2.stepAux s r (fun k => (t k).map Subtype.val) := by
  induction s generalizing r t with
  | push k f s ih => erw [encode,TM2.stepAux,ih,erase_update,TM2.stepAux]
  | pop k f s ih =>
    erw [encode,TM2.stepAux,ih,erase_update,TM2.stepAux,List.head?_map,List.map_tail]
  | peek k f s ih => erw [encode,TM2.stepAux,ih,TM2.stepAux,List.head?_map]
  | load f s ih => erw [encode,TM2.stepAux,ih,TM2.stepAux]
  | branch f a b iha ihb =>
    rw [encode,TM2.stepAux,TM2.stepAux]
    cases f r
    · apply ihb
    · apply iha
  | goto | halt => rfl

variable (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (output : M.Γ M.k₁ ≃ Bool)

local notation "V" => (restrict M input output)

private theorem initial (data : List Bool) :
    erase (initList (V).tm (data.map (V).input.symm)) = initList M (data.map input.symm) := by
  refine congrArg (TM2.Cfg.mk (some M.main) M.initialState) ?_
  funext k
  by_cases hk : k = M.k₀
  · subst k
    refine Eq.trans ?_ (init_at M (data.map input.symm)).symm
    erw [init_at (V).tm,List.map_map]
    rfl
  · refine Eq.trans ?_ (init_else M (data.map input.symm) hk).symm
    erw [init_else (V).tm _ hk]
    rfl

attribute [local instance] FinTM2.σFin in
private theorem commutes (x : Option (V).tm.Cfg) :
    ((x.bind (V).tm.step).map erase) = (x.map erase).bind M.step := by
  rcases x with _ | ⟨_|l,r,t⟩
  · rfl
  · rfl
  · exact congrArg some (encode_step (M.m l) _ r t)

/-- Restrict the work alphabets while preserving the register and
every tape at an arbitrary bounded step, including intermediate states. -/
theorem realize {ticks : Nat} (data : List Bool) (d : M.Cfg)
    (run : EvalsToInTime M.step (initList M (data.map input.symm)) (some d) ticks) :
    ∃ c : (V).tm.Cfg, Nonempty (EvalsToInTime (V).tm.step
      (initList (V).tm (data.map (V).input.symm)) (some c) ticks) ∧ erase c = d := by
  let start := initList (V).tm (data.map (V).input.symm)
  let state (i : Nat) := (flip bind (V).tm.step)^[i] (some start)
  have trace (i : Nat) : (state i).map erase =
      (flip bind M.step)^[i] (some (initList M (data.map input.symm))) := by
    induction i with
    | zero => exact congrArg some (initial M input output _)
    | succ i ih =>
      unfold state at *
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (flip bind M.step)]
      exact (commutes M input output _).trans (congrArg (flip bind M.step) ih)
  have e := (trace run.steps).trans run.evals_in_steps
  cases hs : state run.steps with
  | none => rw [hs] at e; cases e
  | some c =>
    rw [hs] at e
    have eq : erase c = d := Option.some.inj e
    exact ⟨c,⟨⟨⟨run.steps,hs⟩,run.steps_le_m⟩⟩,eq⟩

theorem simulate {n ticks : Nat} (fixed : List Bool) (x : Transcript n) (bit : Bool)
    (d : M.Cfg) (run : EvalsToInTime M.step (initList M ((fixed ++ List.ofFn x).map input.symm))
      (some d) ticks) (halt : d.l = none) (out : d.stk M.k₁ = [output.symm bit]) :
    (V).Runs ticks fixed x bit := by
  obtain ⟨c,steps,rfl⟩ := realize M input output _ _ run
  refine ⟨c,steps,halt,?_⟩
  apply List.map_injective_iff.mpr (@Subtype.val_injective _ (fun z => Sigma.mk M.k₁ z ∈ pool M input output))
  exact out

end NPOracle.TodaExistential.Timed.FiniteControl
