import Theoretical.Rank.ActualRankValueQueryTMModel
import Theoretical.Machines.BitOracle.BitValueOraclePhase
import Theoretical.Machines.Core.RawNatCompareTM
import Theoretical.Rank.RankInstanceTM
import Theoretical.Machines.Core.StackSnapshotTM
import Theoretical.Machines.Core.StackClearTM
import Theoretical.Machines.Core.StackRunSize
import Theoretical.Rank.EncodingConsumption
import Theoretical.Rank.RankOracleTime
import Theoretical.Machines.BitOracle.BitMachineComposeBridge

namespace NPOracle.ActualRankValueQueryTM

open Turing StateTransition ThresholdEncoding BitOracleTime

noncomputable section

local notation "rankStep" => machine.step actualRankBits

private abbrev Runs (a b : Cfg) (n : Nat) := Nonempty (EvalsToInTime rankStep a (some b) n)

private theorem config_eq {a b : Cfg} (l : a.l = b.l) (r : a.var = b.var) (t : a.stk = b.stk) : a = b := by
  cases a
  cases b
  cases l
  cases r
  cases t
  rfl

private theorem one {a b : Cfg} (h : rankStep a = some b) : Runs a b 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩

private theorem follow {a b c : Cfg} {p q : Nat} (h : Runs a b p) (k : Runs b c q) : Runs a c (p+q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans rankStep p q _ _ _ h k⟩

private theorem widen {a b : Cfg} {p q : Nat} (h : Runs a b p) (le : p ≤ q) : Runs a b q := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

private theorem snap_inj : Function.Injective snapshotPhase.slot := by
  intro a b e
  cases a <;> cases b <;> rename_i j k <;> cases j <;> cases k <;> cases e <;> rfl

private theorem work_inj : Function.Injective compilerPhase.slot := fun _ _ e => Stack.work.inj e

private theorem cmp_inj : Function.Injective comparePhase.slot := by
  intro a b e
  cases a <;> cases b <;> rename_i x y <;> cases x <;> cases y <;> cases e <;> rfl

private def liveTapes (raw : List Bool) (work : ∀ k, List (RankInstanceTM.Alphabet k)) : Tapes :=
  fun | .archive => raw | .work k => work k | _ => []

private theorem work_place (raw : List Bool) (w : ∀ k, List (RankInstanceTM.Alphabet k)) :
    StackPhaseLink.place compilerPhase (liveTapes raw (fun _ => [])) w = liveTapes raw w := by
  apply StackPhaseLink.place_agrees _ work_inj
  · intro k
    rfl
  · intro k h
    cases k <;> try rfl
    rename_i slot
    exact False.elim (h ⟨slot,rfl⟩)

private def archiveOnly (raw : List Bool) : Tapes := liveTapes raw (fun _ => [])

private def snapFrame (raw copy : List Bool) : Tapes :=
  liveTapes raw (initList RankInstanceTM.machine copy).stk

private theorem snap_place (raw copy : List Bool) (l : Option (StackSnapshotTM.Label archiveSlots)) :
    (StackPhaseLink.image snapshotPhase (fun _ => [])
      (StackSnapshotTM.config archiveSlots l (fun _ => raw) (fun _ => []) (fun _ => copy))).stk =
      snapFrame raw copy := by
  apply StackPhaseLink.place_agrees _ snap_inj
  · intro k
    cases k <;> rfl
  · intro k miss
    cases k with
    | archive => exact False.elim (miss ⟨.source (),rfl⟩)
    | archiveScratch => exact False.elim (miss ⟨.scratch (),rfl⟩)
    | work k =>
      by_cases e : k = RankInstanceTM.machine.k₀
      · subst k
        exact False.elim (miss ⟨.target (),rfl⟩)
      · exact BitMachineCompose.init_else RankInstanceTM.machine copy e
    | reply | low | answer => rfl

private theorem snap_start (raw : List Bool) :
    StackPhaseLink.image snapshotPhase (fun _ => [])
      (StackSnapshotTM.ready archiveSlots (0,false) (fun _ => raw) (fun _ => []) (fun _ => []))
      = initList machine.toFinTM2 raw := by
  rw [show StackSnapshotTM.ready archiveSlots (0,false) (fun _ => raw) (fun _ => []) (fun _ => []) =
    StackSnapshotTM.config archiveSlots (some (0,false)) (fun _ => raw) (fun _ => []) (fun _ => []) from rfl]
  apply config_eq <;> try rfl
  rw [snap_place]
  funext k
  cases k with
  | work slot =>
    change (initList RankInstanceTM.machine []).stk slot = []
    by_cases e : slot = RankInstanceTM.machine.k₀
    · subst slot
      exact BitMachineCompose.init_at _ _
    · exact BitMachineCompose.init_else _ _ e
  | archive | archiveScratch | reply | low | answer => rfl

private theorem snap_bridge (raw : List Bool) :
    rankStep (StackPhaseLink.image snapshotPhase (fun _ => [])
      (StackSnapshotTM.config archiveSlots none (fun _ => raw) (fun _ => []) (fun _ => raw))) =
      some (StackPhaseLink.image compilerPhase (archiveOnly raw) (initList RankInstanceTM.machine raw)) := by
  change some (⟨some (.compile RankInstanceTM.machine.main), {}, _⟩ : Cfg) = _
  apply congrArg some
  apply config_eq <;> try rfl
  exact (snap_place raw raw none).trans (work_place raw _).symm

private theorem run_archive (raw : List Bool) : Runs (initList machine.toFinTM2 raw)
    (StackPhaseLink.image compilerPhase (archiveOnly raw) (initList RankInstanceTM.machine raw))
      (2*(raw.length+1)+1+1) := by
  have snap := StackSnapshotTM.run_snapshot (Γ := fun _ : Unit => Bool) archiveSlots (by simp [archiveSlots])
    () () (fun _ => raw) (fun _ => []) raw.length (fun _ => le_rfl)
  have target : StackSnapshotTM.targets archiveSlots (fun _ => raw) (fun _ => []) = (fun _ => raw) := by
    funext u
    simp [StackSnapshotTM.targets,archiveSlots]
  rw [target] at snap
  have lifted := BitValueOracleTime.quiet_phase_run machine actualRankBits snapshotPhase snap_inj (fun _ => rfl)
    (fun _ => []) (StackSnapshotTM.instructions archiveSlots) (fun _ => rfl) (fun _ => rfl) snap
  have lifted' : Runs (initList machine.toFinTM2 raw) _ (archiveSlots.length * (2*(raw.length+1))+1) :=
    (snap_start raw) ▸ lifted
  simpa only [archiveSlots,List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul] using
    follow lifted' (one (snap_bridge raw))

private def compareStores (frame : Tapes) (left right lowL lowR : List Bool) : Tapes := fun k =>
  match k with
  | .work (.compiler .source) => left
  | .reply => right
  | .low false => lowL
  | .low true => lowR
  | k => frame k

private theorem cmp_place (frame : Tapes) (l : Option RawNatCompareTM.Label) (le : Bool)
    (left right lowL lowR : List Bool) :
    (StackPhaseLink.image comparePhase frame (RawNatCompareTM.config l le ⟨left,right,lowL,lowR⟩)).stk =
      compareStores frame left right lowL lowR := by
  apply StackPhaseLink.place_agrees _ cmp_inj
  · intro k
    cases k <;> rename_i r <;> cases r <;> rfl
  · intro k miss
    cases k with
    | reply => exact False.elim (miss ⟨.input true,rfl⟩)
    | low r => exact False.elim (miss ⟨.digit r,by cases r <;> rfl⟩)
    | work k =>
      cases k with
      | compiler k =>
        cases k <;> first | rfl | exact False.elim (miss ⟨.input false,rfl⟩)
      | header | arity | collected | output => rfl
    | archive | archiveScratch | answer => rfl

private theorem enter_compare (raw : List Bool) (I : ActualRankEncoding.Instance) (signs cut : List Bool) :
    let work := RankInstanceTM.final I signs cut
    let frame := liveTapes raw work.stk
    rankStep (StackPhaseLink.image compilerPhase (archiveOnly raw) work) =
      some (StackPhaseLink.image comparePhase frame (RawNatCompareTM.start cut (actualRankBits raw))) := by
  dsimp only
  change some (⟨some (.compare (.reverse false)), {},
    Function.update (StackPhaseLink.place compilerPhase (archiveOnly raw) (RankInstanceTM.final I signs cut).stk)
      Stack.reply ((actualRankBits
        (((StackPhaseLink.place compilerPhase (archiveOnly raw) (RankInstanceTM.final I signs cut).stk)
          Stack.archive).map (Equiv.refl Bool))).map (Equiv.refl Bool).symm)⟩ : Cfg) = _
  have placed : StackPhaseLink.place compilerPhase (archiveOnly raw) (RankInstanceTM.final I signs cut).stk =
      liveTapes raw (RankInstanceTM.final I signs cut).stk := work_place raw _
  rw [placed]
  apply congrArg some
  apply config_eq <;> try rfl
  rw [show RawNatCompareTM.start cut (actualRankBits raw) =
    RawNatCompareTM.config (some (.reverse false)) true ⟨cut,actualRankBits raw,[],[]⟩ from rfl, cmp_place]
  simp only [liveTapes, Equiv.refl_symm]
  funext k
  cases k with
  | work k =>
    rw [Function.update_of_ne (by intro h; cases h)]
    cases k with
    | compiler k => cases k <;> rfl
    | header | arity | collected | output => rfl
  | reply =>
    rw [Function.update_self]
    change (actualRankBits (raw.map id)).map id = actualRankBits raw
    simp only [List.map_id_fun,id_eq]
  | archive | archiveScratch | answer => rfl
  | low r => cases r <;> rfl

private theorem erase_phase_image (frame s : Tapes) (l : Option (StackClearTM.Label garbage)) :
    (StackPhaseLink.image clearPhase frame ⟨l,false,s⟩).stk = s := by
  funext k
  exact StackPhaseLink.place_here clearPhase (fun _ _ e => e) frame s k

private theorem clear_to_final (b : Bool) (s : Tapes) (answer : s .answer = [b]) :
    StackClearTM.erased garbage s = outputTapes b := by
  funext k
  have member : k ∈ garbage ↔ k ≠ .answer := by simp [garbage]
  cases k <;> simp [StackClearTM.erased,member,outputTapes,answer]

private theorem run_cleanup (frame : Tapes) (b : Bool) (bound : Nat) (blank : frame .answer = [])
    (len : ∀ k, (compareStores frame [] [] [] [] k).length ≤ bound) :
    Runs (StackPhaseLink.image comparePhase frame (RawNatCompareTM.final b)) (final b)
      (1+(garbage.length*(bound+2)+1)+1) := by
  let s := Function.update (compareStores frame [] [] [] []) Stack.answer [b]
  have add : s .answer = [b] := by simp [s]
  have size : ∀ k, (s k).length ≤ bound+1 := by
    intro k
    by_cases e : k = .answer
    · subst k
      rw [add]
      simp
    · rw [show s k = compareStores frame [] [] [] [] k from Function.update_of_ne e _ _]
      exact (len k).trans (Nat.le_succ _)
  have run := StackClearTM.run_clear (Γ := Alphabet) garbage Stack.archive Stack.answer s (bound+1) size
  have lifted := BitValueOracleTime.quiet_phase_run machine actualRankBits clearPhase (fun _ _ e => e) (fun _ => rfl)
    (fun _ => []) (StackClearTM.instructions garbage) (fun _ => rfl) (fun _ => rfl) run
  have record : rankStep (StackPhaseLink.image comparePhase frame (RawNatCompareTM.final b)) =
      some (StackPhaseLink.image clearPhase (fun _ => []) (StackClearTM.ready garbage 0 s)) := by
    change some (⟨some (.erase 0), {}, Function.update
      (StackPhaseLink.image comparePhase frame (RawNatCompareTM.final b)).stk Stack.answer
      (b :: (StackPhaseLink.image comparePhase frame (RawNatCompareTM.final b)).stk Stack.answer)⟩ : Cfg) = _
    apply congrArg some
    apply config_eq <;> try rfl
    rw [show RawNatCompareTM.final b = RawNatCompareTM.config none b ⟨[],[],[],[]⟩ from rfl,
      cmp_place, show (StackPhaseLink.image clearPhase (fun _ => []) (StackClearTM.ready garbage 0 s)).stk = s
        from erase_phase_image _ _ _]
    have empty : compareStores frame [] [] [] [] Stack.answer = [] := blank
    rw [empty]
  have stop : rankStep (StackPhaseLink.image clearPhase (fun _ => []) (StackClearTM.final garbage s)) =
      some (final b) := by
    change some (⟨none, {}, (StackPhaseLink.image clearPhase (fun _ => []) (StackClearTM.final garbage s)).stk⟩ : Cfg) = _
    apply congrArg some
    apply config_eq <;> try rfl
    exact (erase_phase_image _ _ _).trans (clear_to_final b s add)
  have paired := follow (follow (one record) lifted) (one stop)
  have ticks (c n : Nat) : 1+(c*(n+1+1)+1)+1 = 1+(c*(n+2)+1)+1 := by
    rw [Nat.add_assoc n 1 1]
  exact ticks _ _ ▸ paired

private theorem actual_value_length {raw : List Bool} {I : ActualRankEncoding.Instance}
    (read : ActualRankEncoding.readInstance raw = some I) : (actualRankBits raw).length = I.queries := by
  simp [actualRankBits,read]

/-- A raw, well-formed actual-rank instance makes one string-valued rank
call. The machine compares its original threshold to the reply, writes
one Boolean, and clears every other tape within a polynomial clock. -/
theorem run_rank_value_query {raw : List Bool} {I : ActualRankEncoding.Instance}
    (read : ActualRankEncoding.readInstance raw = some I) :
    Runs (initList machine.toFinTM2 raw)
      (final (decide (I.threshold ≤ readNat (actualRankBits raw)))) (clock raw.length) := by
  obtain ⟨signs, cut, _, _, thresholdValue, thresholdLength, compiled, _⟩ :=
    RankInstanceTM.compile_decoded_instance_with_tapes read
  let work := RankInstanceTM.final I signs cut
  let frame := liveTapes raw work.stk
  have replyLen : (actualRankBits raw).length ≤ raw.length :=
    (actual_value_length read).le.trans (by
      have h := ActualRankEncoding.readInstance_nodes read
      omega)
  have cp : Runs (StackPhaseLink.image compilerPhase (archiveOnly raw) (initList RankInstanceTM.machine raw))
      (StackPhaseLink.image compilerPhase (archiveOnly raw) work) (compileClock raw.length) :=
    BitValueOracleTime.quiet_phase_run machine actualRankBits compilerPhase work_inj (fun _ => rfl)
      (archiveOnly raw) RankInstanceTM.instructions (fun _ => rfl) (fun _ => rfl) compiled
  have cmp := BitValueOracleTime.quiet_phase_run machine actualRankBits comparePhase cmp_inj (fun _ => rfl)
    frame RawNatCompareTM.instructions (fun _ => rfl) (fun _ => rfl)
    (RawNatCompareTM.run_compare cut (actualRankBits raw))
  rw [thresholdValue] at cmp
  have cm := widen cmp (show RawNatCompareTM.timeBound cut.length (actualRankBits raw).length ≤
      RawNatCompareTM.timeBound raw.length raw.length from by unfold RawNatCompareTM.timeBound; omega)
  have slots (k : RankInstanceTM.Stack) : (work.stk k).length ≤
      raw.length+compileClock raw.length*StackRunSize.machineBound RankInstanceTM.machine := by
    have source : ((initList RankInstanceTM.machine raw).stk k).length ≤ raw.length := by
      by_cases e : k = RankInstanceTM.machine.k₀
      · subst k
        exact le_of_eq (congrArg List.length (BitMachineCompose.init_at RankInstanceTM.machine raw))
      · have blank := BitMachineCompose.init_else RankInstanceTM.machine raw e
        exact (congrArg List.length blank).le.trans (Nat.zero_le _)
    exact (StackRunSize.length_after_run RankInstanceTM.machine compiled k).trans (Nat.add_le_add_right source _)
  have allSlots (k : Stack) : (compareStores frame [] [] [] [] k).length ≤
      raw.length+compileClock raw.length*StackRunSize.machineBound RankInstanceTM.machine := by
    cases k with
    | archive => exact Nat.le_add_right _ _
    | archiveScratch | reply | answer => exact Nat.zero_le _
    | low side => cases side <;> exact Nat.zero_le _
    | work k =>
      cases k with
      | compiler k => cases k <;> exact Nat.zero_le _
      | header | arity | collected | output => exact slots _
  have clear := run_cleanup frame (decide (I.threshold ≤ readNat (actualRankBits raw))) _ rfl allSlots
  have run := follow (follow (follow (follow (run_archive raw) cp) (one (enter_compare raw I signs cut))) cm) clear
  exact widen run (by unfold clock clockAt; omega)

/-- The threshold checker has the same bit as any NEXP₂ decision
language after the ordinary polynomial-time last-bit tiling reduction. -/
theorem decide_nexp_query (language : List Bool → Prop) (inClass : NondeterministicTime.NEXP₂ language) :
    ∃ reduce : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id reduce) ∧
      ∀ raw, Runs (initList machine.toFinTM2 (reduce raw))
        (final (characteristic language raw)) (clock (reduce raw).length) := by
  obtain ⟨reduce,timed,correct⟩ := actual_rank_one_value_call language inClass
  refine ⟨reduce,timed,fun raw => ?_⟩
  obtain ⟨I,read,answer⟩ := correct raw
  have truth : decide (I.threshold ≤ readNat (actualRankBits (reduce raw))) = characteristic language raw := by
    unfold characteristic
    by_cases h : language raw
    · have yes := answer.mp h
      simp [h,yes]
    · have no : ¬I.threshold ≤ readNat (actualRankBits (reduce raw)) := fun t => h (answer.mpr t)
      simp [h,no]
  simpa only [truth] using run_rank_value_query read

end

end NPOracle.ActualRankValueQueryTM
