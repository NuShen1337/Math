import Theoretical.Machines.BitOracle.BitValueOraclePrecomposeModel
import Theoretical.Machines.BitOracle.BitValueOraclePhase
import Theoretical.Machines.BitOracle.BitMachineCompose

namespace NPOracle.BitValueOraclePrecompose

open Turing StateTransition BitMachineCompose

variable {A : FinTM2} {ins : A.Γ A.k₀ ≃ Bool} {out : A.Γ A.k₁ ≃ Bool}
  {B : BitValueOracleTime.Machine} {oracle : List Bool → List Bool}

local notation "preStep" => BitValueOracleTime.Machine.step (machine A ins out B) oracle

private abbrev Runs (ins : A.Γ A.k₀ ≃ Bool) (out : A.Γ A.k₁ ≃ Bool)
    (oracle : List Bool → List Bool) (x y : Cfg A B.toFinTM2) (n : Nat) :=
  Nonempty (EvalsToInTime ((machine A ins out B).step oracle) x (some y) n)

private theorem one {x y : Cfg A B.toFinTM2} (h : preStep x = some y) : Runs ins out oracle x y 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩

private theorem follow {x y z : Cfg A B.toFinTM2} {p q : Nat}
    (h : Runs ins out oracle x y p) (k : Runs ins out oracle y z q) : Runs ins out oracle x z (p+q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans preStep p q _ _ _ h k⟩

private theorem ordinary {x : Cfg A B.toFinTM2} {l : Label A.Λ B.Λ}
    (atLabel : x.l = some l) (quiet : calls B l = false) :
    preStep x = (BitMachineCompose.machine A B.toFinTM2 out B.inputAlphabet).step x := by
  unfold BitValueOracleTime.Machine.step
  rw [atLabel]
  change (if calls B l then _ else _) = _
  simp only [quiet,Bool.false_eq_true,↓reduceIte]

private theorem second_step {src dst : B.Config} (run : B.step oracle src = some dst) :
    preStep (StackPhaseLink.image (secondPhase A B.toFinTM2) (fun _ => []) src) =
      some (StackPhaseLink.image (secondPhase A B.toFinTM2) (fun _ => []) dst) := by
  let _ := B.kDecidableEq
  obtain ⟨l,r,t⟩ := src
  cases l with
  | none => cases run
  | some l =>
    let P := secondPhase A B.toFinTM2
    have inj : Function.Injective P.slot := fun _ _ e => Option.some.inj (Sum.inr.inj e)
    let c : B.Config := ⟨some l,r,t⟩
    change preStep (StackPhaseLink.image P (fun _ => []) c) = _
    cases ask : B.calls l with
    | false =>
      rw [ordinary (x := StackPhaseLink.image P (fun _ => []) c) (l := .second l) rfl ask]
      have step : B.toFinTM2.step c = some dst := by
        simpa only [c,BitValueOracleTime.Machine.step,ask,Bool.false_eq_true,↓reduceIte] using run
      exact StackPhaseLink.embed_step P inj (fun _ => rfl) (fun _ => []) B.m _ (fun _ => rfl) step
    | true =>
      let v := (oracle ((t B.queryStack).map B.queryAlphabet)).map B.replyAlphabet.symm
      let replaced := Function.update t B.replyStack v
      have row : (some (TM2.stepAux (B.resume l) r replaced) : Option B.Config) = some dst := by
        simpa only [BitValueOracleTime.Machine.step,ask,↓reduceIte,replaced,v] using run
      have read : StackPhaseLink.place P (fun _ => []) t (P.slot B.queryStack) = t B.queryStack :=
        StackPhaseLink.place_here P inj (fun _ => []) t B.queryStack
      have update : Function.update (StackPhaseLink.place P (fun _ => []) t) (P.slot B.replyStack) v =
          StackPhaseLink.place P (fun _ => []) replaced :=
        StackPhaseLink.place_update P inj (fun _ => []) t B.replyStack v
      change (if B.calls l then some (TM2.stepAux (StackPhaseLink.code P (B.resume l)) (P.save r)
        (Function.update (StackPhaseLink.place P (fun _ => []) t) (P.slot B.replyStack)
          ((oracle ((StackPhaseLink.place P (fun _ => []) t (P.slot B.queryStack)).map B.queryAlphabet)).map
            B.replyAlphabet.symm))) else _) = _
      simp only [ask,↓reduceIte,read]
      have gate : Function.update (StackPhaseLink.place P (fun _ => []) t) (P.slot B.replyStack)
          ((oracle ((t B.queryStack).map B.queryAlphabet)).map B.replyAlphabet.symm) =
          StackPhaseLink.place P (fun _ => []) replaced := update
      rw [gate, StackPhaseLink.code_aux P inj (fun _ => rfl), Option.some.inj row]

private theorem run_save (src : List (A.Γ A.k₁)) (scratch : List Bool) :
    Runs ins out oracle (bridge A B.toFinTM2 .save src scratch [])
      (bridge A B.toFinTM2 .restore [] ((src.map out).reverse ++ scratch) []) (src.length+1) := by
  induction src generalizing scratch with
  | nil =>
    exact one ((ordinary (out := out) (l := .save) rfl rfl).trans (save_last scratch))
  | cons bit src ih =>
    have step := (ordinary (ins := ins) (out := out) (oracle := oracle) (l := .save)
      (x := bridge A B.toFinTM2 .save (bit::src) scratch []) rfl rfl).trans (save_step bit src scratch)
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm 1 (src.length+1)] using follow (one step) (ih (out bit::scratch))

private theorem run_restore (src : List Bool) (dst : List (B.Γ B.k₀)) :
    Runs ins out oracle (bridge A B.toFinTM2 .restore [] src dst)
      (StackPhaseLink.image (secondPhase A B.toFinTM2) (fun _ => [])
        (initList B.toFinTM2 (src.reverse.map B.inputAlphabet.symm ++ dst))) (src.length+1) := by
  induction src generalizing dst with
  | nil =>
    exact one ((ordinary (out := out) (l := .restore) rfl rfl).trans (restore_last dst))
  | cons bit src ih =>
    have step := (ordinary (ins := ins) (out := out) (oracle := oracle) (l := .restore)
      (x := bridge A B.toFinTM2 .restore [] (bit::src) dst) rfl rfl).trans (restore_step bit src dst)
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.singleton_append,List.length_cons,Nat.add_comm 1 (src.length+1)] using
      follow (one step) (ih (B.inputAlphabet.symm bit::dst))

private theorem run_bridge (word : List Bool) :
    Runs ins out oracle (bridge A B.toFinTM2 .save (word.map out.symm) [] [])
      (StackPhaseLink.image (secondPhase A B.toFinTM2) (fun _ => [])
        (initList B.toFinTM2 (word.map B.inputAlphabet.symm))) (2*(word.length+1)) := by
  have restored : (word.map out.symm).map out = word := by simp [List.map_map,Function.comp_def]
  have save := run_save (ins := ins) (out := out) (B := B) (oracle := oracle) (word.map out.symm) []
  simp only [restored,List.append_nil,List.length_map] at save
  have restore := run_restore (ins := ins) (out := out) (B := B) (oracle := oracle) word.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at restore
  rw [two_mul]
  exact follow save restore

private theorem finish_step (bits : List (B.Γ B.k₁)) :
    preStep (StackPhaseLink.image (secondPhase A B.toFinTM2) (fun _ => []) (haltList B.toFinTM2 bits)) =
      some (haltList (machine A ins out B).toFinTM2 bits) := by
  refine congrArg (fun t => some (TM2.Cfg.mk (none : Option (Label A.Λ B.Λ))
    (.inl A.initialState : Register A B.toFinTM2) t)) ?_
  apply StackPhaseLink.place_agrees _ (fun _ _ e => Option.some.inj (Sum.inr.inj e))
  · intro k
    by_cases same : k = B.k₁
    · subst k
      exact (halt_at (machine A ins out B).toFinTM2 bits).trans (halt_at B.toFinTM2 bits).symm
    · have other : (Sum.inr (some k) : Slot A B) ≠ .inr (some B.k₁) := fun e => same (Option.some.inj (Sum.inr.inj e))
      exact (halt_else (machine A ins out B).toFinTM2 bits other).trans (halt_else B.toFinTM2 bits same).symm
  · intro k h
    rcases k with (u | (_ | v))
    · exact halt_else (machine A ins out B).toFinTM2 bits Sum.inl_ne_inr
    · exact halt_else (machine A ins out B).toFinTM2 bits (fun e => Option.some_ne_none _ (Sum.inr.inj e).symm)
    · exact False.elim (h ⟨v,rfl⟩)

/-- Ordinary polynomial preprocessing and a value-oracle phase share a
finite controller. The intermediate tape transfer has a linear clock. -/
theorem run_precompose (input : List (A.Γ A.k₀)) (mid : List Bool) (bits : List (B.Γ B.k₁))
    {p q : Nat} (first : TM2OutputsInTime A input (some (mid.map out.symm)) p)
    (second : Nonempty (EvalsToInTime (B.step oracle) (initList B.toFinTM2 (mid.map B.inputAlphabet.symm))
      (some (haltList B.toFinTM2 bits)) q)) :
    Runs ins out oracle (initList (machine A ins out B).toFinTM2 input)
      (haltList (machine A ins out B).toFinTM2 bits) (p+q+2*(mid.length+1)+2) := by
  have firstRun := BitValueOracleTime.quiet_phase_run (machine A ins out B) oracle (firstPhase A B.toFinTM2)
    (fun _ _ e => Sum.inl.inj e) (fun _ => rfl) (fun _ => []) A.m (fun _ => rfl) (fun _ => rfl) ⟨first⟩
  rw [first_start (out := out) (inp := B.inputAlphabet)] at firstRun
  have bridgeStart := (ordinary (ins := ins) (out := out) (oracle := oracle) (l := .begin)
    (x := StackPhaseLink.image (firstPhase A B.toFinTM2) (fun _ => []) (haltList A (mid.map out.symm))) rfl rfl).trans
      (bridge_start (out := out) (inp := B.inputAlphabet) _)
  have b := map_timed_run (StackPhaseLink.image (secondPhase A B.toFinTM2) (fun _ => []))
    (fun _ _ => second_step (ins := ins) (out := out)) second
  have all := follow (follow (follow (follow firstRun (one bridgeStart))
    (run_bridge (ins := ins) (out := out) (oracle := oracle) mid)) b) (one (finish_step bits))
  have ticks : p+1+2*(mid.length+1)+q+1 = p+q+2*(mid.length+1)+2 := by omega
  exact ticks ▸ all

end NPOracle.BitValueOraclePrecompose
