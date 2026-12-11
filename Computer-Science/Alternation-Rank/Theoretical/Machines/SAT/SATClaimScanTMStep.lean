import Theoretical.Machines.SAT.SATClaimScanTMModel
import Theoretical.Machines.SAT.SATClaimRowTM
import Theoretical.Machines.SAT.SATRowFeedTM

namespace NPOracle.SATClaimScanTM

open Turing StateTransition SATQueryCertificate

noncomputable section

abbrev RunsIn (G : Generator) (a b : Cfg G) (n : Nat) : Prop :=
  Nonempty (EvalsToInTime (machine G).step a (some b) n)

private theorem one (G : Generator) {a b : Cfg G} (h : (machine G).step a = some b) : RunsIn G a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

theorem follow (G : Generator) {a b c : Cfg G} {m n : Nat} (h : RunsIn G a b m) (g : RunsIn G b c n) :
    RunsIn G a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine G).step m n a b (some c) first next⟩

private theorem feed_inj (G : Generator) (bad : Bool) : Function.Injective (feedPhase G bad).slot := by
  intro i j e
  change feedSlot G i = feedSlot G j at e
  cases i <;> cases j <;> first | rfl | cases e

private theorem row_inj (G : Generator) (bad : Bool) : Function.Injective (rowPhase G bad).slot :=
  fun _ _ => Sum.inl.inj

def bank (G : Generator) (word witnesses : List Bool) (width : Nat) (before result : List Bool)
    (t : SATRowFeedTM.Tapes) : Tapes G
  | .inl k => SATClaimRowTM.bank G word t.random t.trace witnesses before width result k
  | .inr .coins => t.coins
  | .inr .answers => t.answers
  | .inr .copies => t.copies
  | .inr .coinWidth => t.coinWidth
  | .inr .answerWidth => t.answerWidth
  | .inr .scratch => t.scratch
  | _ => []

private theorem feed_bank (G : Generator) (word witnesses : List Bool) (width : Nat) (before : List Bool)
    (bad : Bool) (l : Option SATRowFeedTM.Label) (v : Option Bool) (t : SATRowFeedTM.Tapes)
    (past : t.past = before.reverse) :
    StackPhaseLink.place (feedPhase G bad) (saved G word witnesses width) (SATRowFeedTM.config l v t).stk =
      bank G word witnesses width before [] t := by
  apply StackPhaseLink.place_agrees _ (feed_inj G bad)
  · intro k
    cases k <;> first | rfl | exact past.symm
  · intro k outside
    rcases k with (((k | (k | u)) | ⟨a,b⟩) | k)
    · rcases k with ((k | u) | k) <;> rfl
    · cases k with
      | trace => exact False.elim (outside ⟨.trace, rfl⟩)
      | before => exact False.elim (outside ⟨.past, rfl⟩)
      | _ => rfl
    · rfl
    · cases a <;> cases b <;> first | rfl | exact False.elim (outside ⟨.random,rfl⟩)
    · cases k with
      | coins => exact False.elim (outside ⟨.coins, rfl⟩)
      | answers => exact False.elim (outside ⟨.answers, rfl⟩)
      | copies => exact False.elim (outside ⟨.copies, rfl⟩)
      | coinWidth => exact False.elim (outside ⟨.coinWidth, rfl⟩)
      | answerWidth => exact False.elim (outside ⟨.answerWidth, rfl⟩)
      | scratch => exact False.elim (outside ⟨.scratch, rfl⟩)
      | _ => rfl

/-- The public input consists only of the three flat streams, the
original word and the four unary dimensions. -/
theorem start_bank (G : Generator) (word coins answers witnesses : List Bool) (count coinWidth calls width : Nat) :
    (start G word coins answers witnesses count coinWidth calls width).stk =
      bank G word witnesses width [] [] (SATRowFeedTM.stream coins answers count coinWidth calls) :=
  feed_bank G word witnesses width [] false (some .next) none (SATRowFeedTM.stream coins answers count coinWidth calls) rfl

private theorem update_result (G : Generator) (word witnesses : List Bool) (width : Nat) (before old new : List Bool)
    (t : SATRowFeedTM.Tapes) :
    Function.update (bank G word witnesses width before old t) (answerTape G) new =
      bank G word witnesses width before new t := by
  funext k
  rcases k with (((((k | u) | k) | k) | k) | k)
  · rw [Function.update_of_ne (by intro h; cases h)]
    rfl
  · exact Function.update_self _ _ _
  · rw [Function.update_of_ne (by intro h; cases h)]
    rfl
  · rw [Function.update_of_ne (by intro h; cases h)]
    rcases k with (k | u)
    · cases k <;> rfl
    · rfl
  · rw [Function.update_of_ne (by intro h; cases h)]
    rcases k with ⟨b,k⟩
    cases b <;> rfl
  · rw [Function.update_of_ne Sum.inr_ne_inl]
    cases k <;> rfl

private def fields (coins answers random trace : List Bool) (copies : Nat) : SATRowFeedTM.Tapes :=
  { copies := List.replicate copies (), coins := coins, answers := answers, random := random, trace := trace }

private def outsideRow (G : Generator) (coins answers : List Bool) (copies : Nat) :=
  bank G [] [] 0 [] [] (fields coins answers [] [] copies)

private theorem enter_row (G : Generator) (word coins answers witnesses random trace : List Bool)
    (copies width : Nat) (bad : Bool) :
    (machine G).step (StackPhaseLink.image (feedPhase G bad) (saved G word witnesses width)
      (SATRowFeedTM.loaded coins answers random trace copies)) =
      some (StackPhaseLink.image (rowPhase G bad) (outsideRow G coins answers copies)
        (SATClaimRowTM.start G word random trace witnesses width)) := by
  let t := fields coins answers random trace copies
  let loaded := bank G word witnesses width [] [] t
  have view : StackPhaseLink.place (feedPhase G bad) (saved G word witnesses width)
      (SATRowFeedTM.loaded coins answers random trace copies).stk = loaded :=
    feed_bank G word witnesses width [] bad none (some true) t rfl
  have row : StackPhaseLink.place (rowPhase G bad) (outsideRow G coins answers copies)
      (SATClaimRowTM.start G word random trace witnesses width).stk = loaded := by
    apply StackPhaseLink.place_agrees _ (row_inj G bad)
    · intro k; rfl
    · rintro (k | k) h
      · exact False.elim (h ⟨k,rfl⟩)
      · cases k <;> rfl
  change TM2.step (instructions G) (StackPhaseLink.image (feedPhase G bad) (saved G word witnesses width)
    (SATRowFeedTM.loaded coins answers random trace copies)) =
    some (StackPhaseLink.image (rowPhase G bad) (outsideRow G coins answers copies)
      (SATClaimRowTM.start G word random trace witnesses width))
  unfold StackPhaseLink.image
  rw [view, row]
  rfl

private theorem collect (G : Generator) (word coins answers rest random trace : List Bool)
    (copies width : Nat) (bad failed : Bool) :
    (machine G).step (StackPhaseLink.image (rowPhase G bad) (outsideRow G coins answers copies)
      (SATClaimRowTM.final G word random trace rest width failed)) =
      some (StackPhaseLink.image (feedPhase G (bad || failed)) (saved G word rest width)
        (SATRowFeedTM.cleanup coins answers random trace copies)) := by
  let t : SATRowFeedTM.Tapes := { fields coins answers random [] copies with past := trace.reverse }
  have view : StackPhaseLink.place (feedPhase G (bad || failed)) (saved G word rest width)
      (SATRowFeedTM.cleanup coins answers random trace copies).stk = bank G word rest width trace [] t :=
    feed_bank G word rest width trace (bad || failed) (some .clearCoins) none t rfl
  have row : StackPhaseLink.place (rowPhase G bad) (outsideRow G coins answers copies)
      (SATClaimRowTM.final G word random trace rest width failed).stk = bank G word rest width trace [failed] t := by
    apply StackPhaseLink.place_agrees _ (row_inj G bad)
    · intro k; rfl
    · rintro (k | k) h
      · exact False.elim (h ⟨k,rfl⟩)
      · cases k <;> rfl
  change TM2.step (instructions G) (StackPhaseLink.image (rowPhase G bad) (outsideRow G coins answers copies)
    (SATClaimRowTM.final G word random trace rest width failed)) =
    some (StackPhaseLink.image (feedPhase G (bad || failed)) (saved G word rest width)
      (SATRowFeedTM.cleanup coins answers random trace copies))
  unfold StackPhaseLink.image
  rw [view, row]
  have target := congrArg (fun s => some (⟨some (.inl (bad || failed,.clearCoins)),.inl none,s⟩ : Cfg G))
    (update_result G word rest width trace [failed] [] t)
  cases bad <;> cases failed <;> exact target

theorem run_empty (G : Generator) (word : List Bool) (coins calls width : Nat) (bad : Bool) :
    RunsIn G (ready G word [] [] [] 0 coins calls width bad) (final G word coins calls width bad) 2 := by
  let t := SATRowFeedTM.stream [] [] 0 coins calls
  let done := SATRowFeedTM.config none (some false) t
  let keep := saved G word [] width
  have beginRun := StackPhaseLink.embed_step (feedPhase G bad) (feed_inj G bad) (fun _ => rfl) keep
    SATRowFeedTM.instructions (instructions G) (fun _ => rfl) (SATRowFeedTM.empty_step coins calls)
  have last : (machine G).step (StackPhaseLink.image (feedPhase G bad) keep done) =
      some (final G word coins calls width bad) := by
    have placed : StackPhaseLink.place (feedPhase G bad) keep done.stk = bank G word [] width [] [] t :=
      feed_bank G word [] width [] bad none (some false) t rfl
    have eq : bank G word [] width [] [bad] t = endTapes G word coins calls width bad := by
      funext k
      rcases k with (k | k)
      · rfl
      · cases k <;> rfl
    change TM2.step (instructions G) (StackPhaseLink.image (feedPhase G bad) keep done) = _
    unfold StackPhaseLink.image
    rw [placed]
    exact congrArg (fun s => some (⟨none, .inl none, s⟩ : Cfg G))
      ((update_result G word [] width [] [] [bad] t).trans eq)
  exact follow G (one G beginRun) (one G last)

/-- Lift a timed row check to the controller that reads the two serialized
input streams, invokes the row machine and restores the counters. -/
theorem run_next (G : Generator) (word coins answers witnesses rest random trace : List Bool)
    (copies width rowTime : Nat) (bad failed : Bool)
    (row : SATClaimRowTM.RunsIn G (SATClaimRowTM.start G word random trace witnesses width)
      (SATClaimRowTM.final G word random trace rest width failed) rowTime) :
    RunsIn G (ready G word (random ++ coins) (trace ++ answers) witnesses (copies + 1) random.length trace.length width bad)
      (ready G word coins answers rest copies random.length trace.length width (bad || failed))
      (stepTime random.length trace.length rowTime) := by
  have front := StackPhaseLink.embed_run (feedPhase G bad) (feed_inj G bad) (fun _ => rfl)
    (saved G word witnesses width) SATRowFeedTM.instructions (instructions G) (fun _ => rfl)
    (SATRowFeedTM.load_row coins answers random trace copies)
  have entered := one G (enter_row G word coins answers witnesses random trace copies width bad)
  have check := StackPhaseLink.embed_run (rowPhase G bad) (row_inj G bad) (fun _ => rfl)
    (outsideRow G coins answers copies) (SATClaimRowTM.instructions G) (instructions G) (fun _ => rfl) row
  have done := one G (collect G word coins answers rest random trace copies width bad failed)
  have clear := StackPhaseLink.embed_run (feedPhase G (bad || failed)) (feed_inj G (bad || failed)) (fun _ => rfl)
    (saved G word rest width) SATRowFeedTM.instructions (instructions G) (fun _ => rfl)
    (SATRowFeedTM.clear_row coins answers random trace copies)
  exact follow G (follow G (follow G (follow G front entered) check) done) clear

end

end NPOracle.SATClaimScanTM
