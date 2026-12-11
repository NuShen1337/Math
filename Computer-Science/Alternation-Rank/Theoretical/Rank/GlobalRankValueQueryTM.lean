import Theoretical.Rank.GlobalRankValueQueryTMModel
import Theoretical.Rank.GlobalRankValueHardness
import Theoretical.Machines.BitOracle.BitValueOraclePhase
import Theoretical.Rank.GlobalRankExpandTM
import Theoretical.Rank.RankInstanceTM
import Theoretical.Machines.Core.RawNatCompareTM
import Theoretical.Machines.Core.StackClearTM
import Theoretical.Machines.Core.StackRunSize
import Theoretical.Rank.EncodingConsumption

namespace NPOracle.GlobalRankValueQueryTM

open Turing StateTransition BitOracleTime ThresholdEncoding

noncomputable section

local notation "rankStep" => machine.step globalRankBits

private abbrev Runs (a b : Cfg) (n : Nat) := Nonempty (EvalsToInTime rankStep a (some b) n)

private theorem one {a b : Cfg} (h : rankStep a = some b) : Runs a b 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩

private theorem follow {a b c : Cfg} {p q : Nat} (h : Runs a b p) (k : Runs b c q) : Runs a c (p+q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans rankStep p q _ _ _ h k⟩

private theorem widen {a b : Cfg} {p q : Nat} (h : Runs a b p) (le : p ≤ q) : Runs a b q := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

private theorem config_eq {a b : Cfg} (l : a.l = b.l) (r : a.var = b.var) (t : a.stk = b.stk) : a = b := by
  cases a
  cases b
  cases l
  cases r
  cases t
  rfl

private theorem expand_inj : Function.Injective expandPhase.slot := by
  intro a b e
  cases a <;> cases b <;> first
    | rename_i i j; cases i <;> cases j <;> cases e <;> rfl
    | rename_i i; cases i <;> cases e
    | cases e <;> rfl

private theorem work_inj : Function.Injective compilerPhase.slot := fun _ _ e =>
  ActualRankValueQueryTM.Stack.work.inj (Sum.inl.inj e)

private theorem cmp_inj : Function.Injective comparePhase.slot := by
  intro a b e
  have h := Sum.inl.inj e
  cases a <;> cases b <;> rename_i x y <;> cases x <;> cases y <;> cases h <;> rfl

private def workTapes (word : List Bool) (arity : List Unit)
    (t : ∀ k, List (RankInstanceTM.Alphabet k)) : Tapes :=
  fun
    | .inl (.work k) => t k
    | .inl .reply => word
    | .inr .arity => arity
    | _ => []

private def received (word : List Bool) : Tapes := workTapes word [] (fun _ => [])

private theorem start_expansion (raw : List Bool) :
    rankStep (initList machine.toFinTM2 raw) =
      some (StackPhaseLink.image expandPhase (received (globalRankBits raw)) (initList GlobalRankExpandTM.machine raw)) := by
  have rd : (initList machine.toFinTM2 raw).stk threshold = raw := BitMachineCompose.init_at _ _
  change some (⟨some (.expand GlobalRankExpandTM.machine.main), {},
    Function.update (initList machine.toFinTM2 raw).stk reply
      ((globalRankBits (((initList machine.toFinTM2 raw).stk threshold).map id)).map id)⟩ : Cfg) = _
  simp only [rd,List.map_id]
  apply congrArg some
  apply config_eq <;> try rfl
  symm
  apply StackPhaseLink.place_agrees _ expand_inj
  · intro k
    by_cases e : k = GlobalRankExpandTM.machine.k₀
    · subst k
      change Function.update (initList machine.toFinTM2 raw).stk reply (globalRankBits raw) threshold =
        (initList GlobalRankExpandTM.machine raw).stk GlobalRankExpandTM.machine.k₀
      rw [Function.update_of_ne (show threshold ≠ reply by intro h; cases h)]
      exact rd.trans (BitMachineCompose.init_at GlobalRankExpandTM.machine raw).symm
    · have ne : expandPhase.slot k ≠ threshold := fun h => e (expand_inj h)
      have noReply : expandPhase.slot k ≠ reply := by
        cases k with
        | header k => cases k <;> intro h <;> cases h
        | remaining | arity | backward => intro h; cases h
      change Function.update (initList machine.toFinTM2 raw).stk reply (globalRankBits raw) (expandPhase.slot k) =
        StackPhaseLink.encodeTape expandPhase k ((initList GlobalRankExpandTM.machine raw).stk k)
      rw [Function.update_of_ne noReply]
      have nil_cast {A B : Type} (same : A = B) : cast (congrArg List same) ([] : List A) = [] := by
        cases same
        rfl
      have encoded : StackPhaseLink.encodeTape expandPhase k ((initList GlobalRankExpandTM.machine raw).stk k) = [] :=
        (congrArg (StackPhaseLink.encodeTape expandPhase k) (BitMachineCompose.init_else GlobalRankExpandTM.machine raw e)).trans
          (nil_cast (expandPhase.alphabet k))
      exact (BitMachineCompose.init_else machine.toFinTM2 raw ne).trans
        encoded.symm
  · intro j outside
    change Function.update (initList machine.toFinTM2 raw).stk reply (globalRankBits raw) j = received (globalRankBits raw) j
    have outsideSource : j ≠ threshold := fun eq => outside ⟨GlobalRankExpandTM.machine.k₀,eq.symm⟩
    by_cases eq : j = reply
    · subst j
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne eq,BitMachineCompose.init_else machine.toFinTM2 raw outsideSource]
      cases j with
      | inl k => cases k <;> first | rfl | exact False.elim (eq rfl)
      | inr k => cases k <;> rfl

private theorem compiled_tapes (word : List Bool) (arity : List Unit)
    (t : ∀ k, List (RankInstanceTM.Alphabet k)) :
    StackPhaseLink.place compilerPhase (workTapes word arity (fun _ => [])) t = workTapes word arity t := by
  apply StackPhaseLink.place_agrees _ work_inj
  · intro k
    rfl
  · intro j outside
    cases j with
    | inl k =>
      cases k <;> first | rfl | exact False.elim (outside ⟨_,rfl⟩)
    | inr k => cases k <;> rfl

private theorem expanded_tapes (value : List Bool) (h : RankHeaderTM.Header) :
    StackPhaseLink.place expandPhase (received value) (GlobalRankExpandTM.final h).stk =
      workTapes value (List.replicate h.queries ()) (initList RankInstanceTM.machine (GlobalRankEncoding.expandedHeader h)).stk := by
  apply StackPhaseLink.place_agrees _ expand_inj
  · intro k
    cases k with
    | header k =>
      cases k <;> rfl
    | remaining | arity | backward => rfl
  · intro k miss
    cases k with
    | inl k =>
      cases k with
      | work j =>
        by_cases eq : j = RankInstanceTM.machine.k₀
        · subst j
          exact False.elim (miss ⟨GlobalRankExpandTM.machine.k₀,rfl⟩)
        · exact BitMachineCompose.init_else _ _ eq
      | archive | archiveScratch | low | reply | answer => rfl
    | inr k =>
      cases k with
      | arity => exact False.elim (miss ⟨.arity,rfl⟩)
      | header | remaining | backward => rfl

private theorem to_compiler (value : List Bool) (h : RankHeaderTM.Header) :
    rankStep (StackPhaseLink.image expandPhase (received value) (GlobalRankExpandTM.final h)) =
      some (StackPhaseLink.image compilerPhase (workTapes value (List.replicate h.queries ()) (fun _ => []))
        (initList RankInstanceTM.machine (GlobalRankEncoding.expandedHeader h))) := by
  change some (⟨some (.compile RankInstanceTM.machine.main), {},
    StackPhaseLink.place expandPhase (received value) (GlobalRankExpandTM.final h).stk⟩ : Cfg) = _
  apply congrArg some
  apply config_eq <;> try rfl
  exact (expanded_tapes value h).trans (compiled_tapes value _ _).symm

private def compareTapes (frame : Tapes) (left right lowL lowR : List Bool) : Tapes := fun k =>
  match k with
  | .inl (.work (.compiler .source)) => left
  | .inl .reply => right
  | .inl (.low false) => lowL
  | .inl (.low true) => lowR
  | k => frame k

private theorem cmp_place (frame : Tapes) (l : Option RawNatCompareTM.Label) (le : Bool)
    (left right lowL lowR : List Bool) :
    (StackPhaseLink.image comparePhase frame (RawNatCompareTM.config l le ⟨left,right,lowL,lowR⟩)).stk =
      compareTapes frame left right lowL lowR := by
  apply StackPhaseLink.place_agrees _ cmp_inj
  · intro k
    cases k <;> rename_i r <;> cases r <;> rfl
  · intro k miss
    cases k with
    | inr _ => rfl
    | inl k =>
      cases k with
      | reply => exact False.elim (miss ⟨.input true,rfl⟩)
      | low r => exact False.elim (miss ⟨.digit r,by cases r <;> rfl⟩)
      | work k =>
        cases k with
        | compiler k => cases k <;> first | rfl | exact False.elim (miss ⟨.input false,rfl⟩)
        | header | arity | collected | output => rfl
      | archive | archiveScratch | answer => rfl

private theorem to_compare (value : List Bool) (arity : List Unit)
    (I : ActualRankEncoding.Instance) (signs cut : List Bool) :
    let work := RankInstanceTM.final I signs cut
    let frame := workTapes value arity work.stk
    rankStep (StackPhaseLink.image compilerPhase (workTapes value arity (fun _ => [])) work) =
      some (StackPhaseLink.image comparePhase frame (RawNatCompareTM.start cut value)) := by
  dsimp only
  change some (⟨some (.compare (.reverse false)), {},
    StackPhaseLink.place compilerPhase (workTapes value arity (fun _ => [])) (RankInstanceTM.final I signs cut).stk⟩ : Cfg) = _
  apply congrArg some
  apply config_eq <;> try rfl
  have tapes := compiled_tapes value arity (RankInstanceTM.final I signs cut).stk
  have begin := cmp_place (workTapes value arity (RankInstanceTM.final I signs cut).stk)
    (some (.reverse false)) true cut value [] []
  exact tapes.trans (Eq.trans (by
    funext k
    cases k with
    | inr k => cases k <;> rfl
    | inl k =>
      cases k with
      | low r => cases r <;> rfl
      | work k =>
        cases k with
        | compiler j => cases j <;> rfl
        | header | arity | collected | output => rfl
      | archive | archiveScratch | reply | answer => rfl) begin.symm)

private theorem erase_place (frame s : Tapes) (l : Option (StackClearTM.Label garbage)) :
    (StackPhaseLink.image clearPhase frame ⟨l,false,s⟩).stk = s := by
  funext k
  exact StackPhaseLink.place_here clearPhase (fun _ _ e => e) frame s k

private theorem run_cleanup (frame : Tapes) (b : Bool) (bound : Nat) (blank : frame result = [])
    (len : ∀ k, (compareTapes frame [] [] [] [] k).length ≤ bound) :
    Runs (StackPhaseLink.image comparePhase frame (RawNatCompareTM.final b))
      (haltList machine.toFinTM2 [b]) (1+(garbage.length*(bound+2)+1)+1) := by
  let _ : Fintype (Alphabet threshold) := inferInstanceAs (Fintype Bool)
  let s := Function.update (compareTapes frame [] [] [] []) result [b]
  have atResult : s result = [b] := Function.update_self _ _ _
  have size (k : Stack) : (s k).length ≤ bound+1 := by
    by_cases e : k = result
    · subst k
      rw [atResult]
      simp
    · rw [show s k = compareTapes frame [] [] [] [] k from Function.update_of_ne e _ _]
      exact (len k).trans (Nat.le_succ _)
  have run := StackClearTM.run_clear (Γ := Alphabet) garbage threshold result s (bound+1) size
  have lifted := BitValueOracleTime.quiet_phase_run machine globalRankBits clearPhase (fun _ _ e => e) (fun _ => rfl)
    (fun _ => []) (StackClearTM.instructions garbage) (fun _ => rfl) (fun _ => rfl) run
  have record : rankStep (StackPhaseLink.image comparePhase frame (RawNatCompareTM.final b)) =
      some (StackPhaseLink.image clearPhase (fun _ => []) (StackClearTM.ready garbage 0 s)) := by
    change some (⟨some (.erase 0), {}, Function.update
      (StackPhaseLink.image comparePhase frame (RawNatCompareTM.final b)).stk result
      (b :: (StackPhaseLink.image comparePhase frame (RawNatCompareTM.final b)).stk result)⟩ : Cfg) = _
    apply congrArg some
    apply config_eq <;> try rfl
    have placed := cmp_place frame none b [] [] [] []
    rw [show (StackPhaseLink.image comparePhase frame (RawNatCompareTM.final b)).stk =
      compareTapes frame [] [] [] [] from placed,
      show (StackPhaseLink.image clearPhase (fun _ => []) (StackClearTM.ready garbage 0 s)).stk = s from erase_place _ _ _]
    have empty : compareTapes frame [] [] [] [] result = [] := blank
    rw [empty]
  have stop : rankStep (StackPhaseLink.image clearPhase (fun _ => []) (StackClearTM.final garbage s)) =
      some (haltList machine.toFinTM2 [b]) := by
    change some (⟨none, {}, (StackPhaseLink.image clearPhase (fun _ => []) (StackClearTM.final garbage s)).stk⟩ : Cfg) = _
    apply congrArg some
    apply config_eq <;> try rfl
    have cleaned : (StackPhaseLink.image clearPhase (fun _ => []) (StackClearTM.final garbage s)).stk =
        StackClearTM.erased garbage s := erase_place _ _ _
    rw [cleaned]
    funext k
    by_cases e : k = result
    · subst k
      have no : result ∉ garbage := by simp [garbage]
      simp only [StackClearTM.erased,ite_eq_right no,atResult]
      exact (BitMachineCompose.halt_at machine.toFinTM2 [b]).symm
    · have yes : k ∈ garbage := by simpa only [garbage,Finset.mem_toList,Finset.mem_erase,Finset.mem_univ,and_true] using e
      simp only [StackClearTM.erased,ite_eq_left yes]
      exact (BitMachineCompose.halt_else machine.toFinTM2 [b] e).symm
  have ticks (c n : Nat) : 1+(c*(n+1+1)+1)+1 = 1+(c*(n+2)+1)+1 := by rw [Nat.add_assoc n 1 1]
  exact ticks _ _ ▸ follow (follow (one record) lifted) (one stop)

/-- A single structural-rank value call on the original raw bits, followed
by a finite comparison against the original threshold and cleanup. -/
theorem run_rank_value_query {raw : List Bool} {I : GlobalRankEncoding.Instance}
    (read : GlobalRankEncoding.readInstance raw = some I) :
    Runs (initList machine.toFinTM2 raw)
      (haltList machine.toFinTM2 [decide (I.threshold ≤ readNat (globalRankBits raw))]) (clock raw.length) := by
  have existsHeader : ∃ h, RankHeaderTM.readHeader raw = some h := by
    cases hr : RankHeaderTM.readHeader raw with
    | none => simp [GlobalRankEncoding.readInstance,hr,bind] at read
    | some h => exact ⟨h,rfl⟩
  obtain ⟨h,header⟩ := existsHeader
  let word := GlobalRankEncoding.expandedHeader h
  have expansion : GlobalRankEncoding.expand raw = word := by
    simp only [GlobalRankEncoding.expand,header,Option.map_some,Option.getD_some,word]
  have decodes : ActualRankEncoding.readInstance word = some (GlobalRankEncoding.toActual I) := by
    rw [← expansion,GlobalRankEncoding.expand_read,read]
    rfl
  have wordSize : word.length ≤ lengthBound raw.length := GlobalRankEncoding.expandedHeader_length header
  have headerSize : h.queries ≤ raw.length := by
    have len := (RankHeaderTM.read_header_success header).2
    omega
  let v := globalRankBits raw
  have valueSize : v.length ≤ raw.length :=
    (global_rank_reply_length read).le.trans (GlobalRankEncoding.exactValueProgram_spec read).2.2.2.1
  have expand := BitValueOracleTime.quiet_phase_run machine globalRankBits expandPhase expand_inj
    (fun _ => rfl) (received v) GlobalRankExpandTM.instructions (fun _ => rfl) (fun _ => rfl)
    (GlobalRankExpandTM.run_expand_success header)
  let J := GlobalRankEncoding.toActual I
  obtain ⟨signs,cut,_,_,cutValue,cutSize,compiled,_⟩ := RankInstanceTM.compile_decoded_instance_with_tapes decodes
  have thresholdValue : readNat cut = I.threshold := cutValue
  let arity := List.replicate h.queries ()
  let work := RankInstanceTM.final J signs cut
  let frame := workTapes v arity work.stk
  let expandPush := StackRunSize.machineBound GlobalRankExpandTM.machine
  let compilePush := StackRunSize.machineBound RankInstanceTM.machine
  have rankTime : ActualRankValueQueryTM.compileClock word.length ≤
      ActualRankValueQueryTM.compileClock (lengthBound raw.length) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right wordSize 1) _)
  have cp : Runs (StackPhaseLink.image compilerPhase (workTapes v arity (fun _ => [])) (initList RankInstanceTM.machine word))
      (StackPhaseLink.image compilerPhase (workTapes v arity (fun _ => [])) work)
      (ActualRankValueQueryTM.compileClock word.length) :=
    BitValueOracleTime.quiet_phase_run machine globalRankBits compilerPhase work_inj (fun _ => rfl)
      (workTapes v arity (fun _ => [])) RankInstanceTM.instructions (fun _ => rfl) (fun _ => rfl) compiled
  let b := decide (I.threshold ≤ readNat v)
  have cmp := BitValueOracleTime.quiet_phase_run machine globalRankBits comparePhase cmp_inj (fun _ => rfl)
    frame RawNatCompareTM.instructions (fun _ => rfl) (fun _ => rfl) (RawNatCompareTM.run_compare cut v)
  rw [thresholdValue] at cmp
  have cm := widen cmp (show RawNatCompareTM.timeBound cut.length v.length ≤
      RawNatCompareTM.timeBound (lengthBound raw.length) raw.length from
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add (cutSize.trans wordSize) valueSize)) _)
  have fresh (k : RankInstanceTM.Stack) : (work.stk k).length ≤ freshBound expandPush compilePush raw.length := by
    have initBound : ((initList RankInstanceTM.machine word).stk k).length ≤ word.length := by
      by_cases e : k = RankInstanceTM.machine.k₀
      · subst k
        exact le_of_eq (congrArg List.length (BitMachineCompose.init_at RankInstanceTM.machine word))
      · have blank := BitMachineCompose.init_else RankInstanceTM.machine word e
        exact (congrArg List.length blank).le.trans (Nat.zero_le _)
    have compiledSize := (StackRunSize.length_after_run RankInstanceTM.machine compiled k).trans
      (Nat.add_le_add initBound (Nat.mul_le_mul_right compilePush rankTime))
    exact compiledSize.trans (Nat.add_le_add_right (wordSize.trans (Nat.le_add_right _ _)) _)
  have allSlots (k : Stack) : (compareTapes frame [] [] [] [] k).length ≤
      freshBound expandPush compilePush raw.length := by
    cases k with
    | inl k =>
      cases k with
      | low r => cases r <;> exact Nat.zero_le _
      | work k =>
        cases k with
        | compiler k => cases k <;> exact Nat.zero_le _
        | header | arity | collected | output => exact fresh _
      | archive | archiveScratch | reply | answer => exact Nat.zero_le _
    | inr k =>
      cases k with
      | arity =>
        change arity.length ≤ _
        simp only [arity,List.length_replicate]
        have incl : raw.length ≤ lengthBound raw.length := by
          unfold lengthBound GlobalRankEncoding.lengthBound
          omega
        exact headerSize.trans (incl.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
      | header | remaining | backward => exact Nat.zero_le _
  have clear := run_cleanup frame b _ rfl allSlots
  have p1 := follow (one (start_expansion raw)) expand
  have p2 := follow p1 (one (to_compiler v h))
  have p3 := follow p2 (widen cp rankTime)
  have p4 := follow p3 (one (to_compare v arity J signs cut))
  have p5 := follow (follow p4 cm) clear
  exact widen p5 (by unfold clock clockAt; dsimp only [expandPush,compilePush]; omega)

end

end NPOracle.GlobalRankValueQueryTM
