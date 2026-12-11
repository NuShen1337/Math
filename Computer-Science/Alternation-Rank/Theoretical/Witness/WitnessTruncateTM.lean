import Theoretical.Witness.WitnessTruncateTMModel
import Theoretical.Machines.Core.UnaryHornerTM
import Theoretical.Rank.RankWitnessPackTM
import Theoretical.Machines.BitOracle.BitMachineComposeBridge

namespace NPOracle.WitnessTruncateTM

open Turing StateTransition NondeterministicTime
open UnaryProductTM (cells)

variable (cs : List Nat)

private abbrev Runs (a b : Cfg cs.length) (n : Nat) :=
  Nonempty (EvalsToInTime (machine cs).step a (some b) n)

private theorem one {a b : Cfg cs.length} (h : (machine cs).step a = some b) : Runs cs a b 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩

private theorem follow {a b c : Cfg cs.length} {p q : Nat} (h : Runs cs a b p) (k : Runs cs b c q) :
    Runs cs a c (p+q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine cs).step p q _ _ _ h k⟩

private theorem set_raw (w : Words) (b : List Bool) :
    Function.update (tapes w) raw b = tapes {w with raw := b} := by
  funext s
  rcases s with (k | k)
  · cases k <;> rfl
  · cases k <;> rfl

private theorem set_rev (w : Words) (b : List Bool) :
    Function.update (tapes w) rev b = tapes {w with reversed := b} := by
  funext s
  rcases s with (k | k)
  · cases k <;> rfl
  · cases k <;> rfl

private theorem set_data (w : Words) (b : List Bool) :
    Function.update (tapes w) data b = tapes {w with data := b} := by
  funext s
  rcases s with (k | k)
  · cases k <;> rfl
  · cases k <;> rfl

private theorem set_counter (w : Words) (b : List Bool) :
    Function.update (tapes w) counter b = tapes {w with count := b} := by
  funext s
  rcases s with (k | k)
  · cases k <;> rfl
  · cases k <;> rfl

private theorem set_horner (w : Words) (k : UnaryHornerTM.Slot) (b : List Bool) :
    Function.update (tapes w) (.inr (some k)) b = tapes {w with horner := Function.update w.horner k b} := by
  funext s
  rcases s with (s | (_ | s))
  · rw [Function.update_of_ne Sum.inl_ne_inr]
    cases s <;> rfl
  · exact Function.update_of_ne (β := fun k => List (Alphabet k)) (a' := .inr (some k))
      (fun e => Option.some_ne_none _ (Sum.inr.inj e).symm) b _
  · by_cases e : s = k
    · subst s
      simp [tapes]
    · rw [Function.update_of_ne (fun ne => e (Option.some.inj (Sum.inr.inj ne)))]
      rw [show tapes {w with horner := Function.update w.horner k b} (.inr (some s)) =
        Function.update w.horner k b s from rfl,Function.update_of_ne e]
      rfl

private abbrev startHorner (n : Nat) :=
  (UnaryHornerTM.config (n := cs.length) (some (.enter 0 false)) false n 0 0).stk

private theorem read_raw (w : Words) : tapes w raw = w.raw := rfl
private theorem read_rev (w : Words) : tapes w rev = w.reversed := rfl
private theorem read_data (w : Words) : tapes w data = w.data := rfl
private theorem read_counter (w : Words) : tapes w counter = w.count := rfl
private theorem read_base (w : Words) : tapes w base = w.horner (.inl false) := rfl
private theorem read_active (n : Nat) (w : Words) :
    tapes w (active n) = w.horner (.inr (UnaryHornerTM.finalSlot n false)) := rfl

local macro "truncate_simp" : tactic =>
  `(tactic| simp only [FinTM2.step,TM2.step,TM2.stepAux,instructions,ready,branchPop,
    Option.map_some,Option.map_none,Option.isSome_some,Option.isSome_none,Option.getD_some,
    Bool.cond_true,Bool.cond_false,List.head?_cons,List.head?_nil,List.tail_cons,List.tail_nil,
    cast_eq,jump,read_raw,read_rev,read_data,read_counter,read_base,read_active,
    set_raw,set_rev,set_data,set_counter,set_horner,cells,List.replicate_succ])

private theorem unary_cons (left : List Bool) (n : Nat) :
    (machine cs).step (ready .unary {raw := true::left, count := cells n, horner := startHorner cs n}) =
      some (ready .unary {raw := left,count := cells (n+1), horner := startHorner cs (n+1)}) := by
  truncate_simp
  have baseChanged : Function.update (startHorner cs n) (.inl false) (true::startHorner cs n (.inl false)) =
      startHorner cs (n+1) := by
    funext k
    rcases k with (k | k) <;> cases k <;> rfl
  exact congrArg (fun h => some (ready (.unary : Label cs.length) {raw := left,count := cells (n+1),horner := h})) baseChanged

private theorem unary_last (left : List Bool) (n : Nat) :
    (machine cs).step (ready .unary {raw := false::left,count := cells n,horner := startHorner cs n}) =
      some (ready .split {raw := left,count := cells n,horner := startHorner cs n}) := by
  truncate_simp
  rfl

private theorem unary_run (left : List Bool) (remaining copied : Nat) :
    Runs cs (ready .unary {raw := cells remaining++false::left,count := cells copied,horner := startHorner cs copied})
      (ready .split {raw := left,count := cells (copied+remaining),horner := startHorner cs (copied+remaining)})
      (remaining+1) := by
  induction remaining generalizing copied with
  | zero => exact one cs (unary_last cs left copied)
  | succ n ih =>
    have all := follow cs (one cs (unary_cons cs (cells n++false::left) copied)) (ih (copied+1))
    simpa only [cells,List.replicate_succ,List.cons_append,Nat.add_right_comm copied 1 n,Nat.add_assoc,
      Nat.add_comm 1 (n+1)] using all

private theorem split_cons (src witness moved : List Bool) (b : Bool) (width : Nat) :
    (machine cs).step (ready .split {raw := b::(src++witness),reversed := moved, count := cells (src.length+1),horner := startHorner cs width}) =
      some (ready .split {raw := src++witness,reversed := b::moved,count := cells src.length,horner := startHorner cs width}) := by
  truncate_simp
  rfl

private theorem split_last (witness moved : List Bool) (width : Nat) :
    (machine cs).step (ready .split {raw := witness,reversed := moved,horner := startHorner cs width}) =
      some (ready .restoreData {raw := witness,reversed := moved,horner := startHorner cs width}) := by
  truncate_simp
  rfl

private theorem split_run (src witness moved : List Bool) (width : Nat) :
    Runs cs (ready .split {raw := src++witness,reversed := moved,count := cells src.length,horner := startHorner cs width})
      (ready .restoreData {raw := witness,reversed := src.reverse++moved,horner := startHorner cs width}) (src.length+1) := by
  induction src generalizing moved with
  | nil => exact one cs (split_last cs witness moved width)
  | cons b src ih =>
    simpa only [List.cons_append,List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      Nat.add_comm 1 (src.length+1)] using follow cs (one cs (split_cons cs src witness moved b width)) (ih (b::moved))

private theorem horner_inj : Function.Injective (hornerPhase cs.length).slot :=
  fun _ _ e => Option.some.inj (Sum.inr.inj e)

private theorem horner_place (w : Words) (h : UnaryHornerTM.Cfg cs.length) :
    StackPhaseLink.place (hornerPhase cs.length) (tapes w) h.stk = tapes {w with horner := h.stk} := by
  apply StackPhaseLink.place_agrees _ (horner_inj cs)
  · intro k
    rfl
  · intro k outside
    rcases k with (k | (_ | k))
    · cases k <;> rfl
    · rfl
    · exact False.elim (outside ⟨k,rfl⟩)

private theorem restoreData_cons (witness dst src : List Bool) (b : Bool) (width : Nat) :
    (machine cs).step (ready .restoreData {raw := witness,data := dst,reversed := b::src,horner := startHorner cs width}) =
      some (ready .restoreData {raw := witness,data := b::dst,reversed := src,horner := startHorner cs width}) := by
  truncate_simp
  rfl

private def frame (witness src : List Bool) : Words := {raw := witness,data := src}

private theorem restoreData_last (witness src : List Bool) (width : Nat) :
    (machine cs).step (ready .restoreData {raw := witness,data := src,horner := startHorner cs width}) =
      some (StackPhaseLink.image (hornerPhase cs.length) (tapes (frame witness src))
        (UnaryHornerTM.config (some (.enter 0 false)) false width 0 0)) := by
  truncate_simp
  apply congrArg some
  exact congrArg (TM2.Cfg.mk (some (.evaluate (.enter 0 false) : Label cs.length)) (some false))
    (horner_place cs (frame witness src) (UnaryHornerTM.config (some (.enter 0 false)) false width 0 0)).symm

private theorem restoreData_run (witness rev dst : List Bool) (width : Nat) :
    Runs cs (ready .restoreData {raw := witness,data := dst,reversed := rev,horner := startHorner cs width})
      (StackPhaseLink.image (hornerPhase cs.length) (tapes (frame witness (rev.reverse++dst)))
        (UnaryHornerTM.config (some (.enter 0 false)) false width 0 0))
      (rev.length+1) := by
  induction rev generalizing dst with
  | nil => exact one cs (restoreData_last cs witness dst width)
  | cons b rev ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      Nat.add_comm 1 (rev.length+1)] using follow cs (one cs (restoreData_cons cs witness dst rev b width)) (ih (b::dst))

private theorem bound_at (width n : Nat) :
    boundTapes cs.length width n (.inr (UnaryHornerTM.finalSlot cs.length false)) = cells n := by
  unfold boundTapes UnaryHornerTM.config
  simp

private theorem change_bound (width n : Nat) (b : List Bool) (value : Nat) (h : b = cells value) :
    Function.update (boundTapes cs.length width n) (.inr (UnaryHornerTM.finalSlot cs.length false)) b =
      boundTapes cs.length width value := by
  subst b
  funext k
  rcases k with (k | k)
  · cases k <;> rfl
  · by_cases e : k = UnaryHornerTM.finalSlot cs.length false
    · subst k
      exact (Function.update_self _ _ _).trans (bound_at cs width value).symm
    · rw [Function.update_of_ne (fun z => e (Sum.inr.inj z))]
      simp [boundTapes,UnaryHornerTM.config,e]

private theorem zero_bound (width : Nat) : boundTapes cs.length width 0 = startHorner cs width := by
  funext k
  rcases k with (k | k)
  · cases k <;> rfl
  · change cells (if k = UnaryHornerTM.finalSlot cs.length false then 0 else 0) =
      cells (if k = false then 0 else 0)
    simp

private def takeWords (witness src saved : List Bool) (width n : Nat) : Words :=
  {raw := witness,data := src,reversed := saved,horner := boundTapes cs.length width n}

private theorem to_take (witness src : List Bool) (width n : Nat) :
    (machine cs).step (StackPhaseLink.image (hornerPhase cs.length) (tapes (frame witness src))
      (UnaryHornerTM.config none (UnaryHornerTM.finalSlot cs.length false) width n 0)) =
      some (ready .take (takeWords cs witness src [] width n)) := by
  change some (⟨some (.take : Label cs.length),none,StackPhaseLink.place (hornerPhase cs.length)
    (tapes (frame witness src)) (boundTapes cs.length width n)⟩ : Cfg cs.length) = _
  exact congrArg (TM2.Cfg.mk (some (.take : Label cs.length)) none)
    (horner_place cs (frame witness src) (UnaryHornerTM.config none (UnaryHornerTM.finalSlot cs.length false) width n 0))
    |> congrArg some

private theorem take_cell (witness src saved : List Bool) (b : Bool) (width n : Nat) :
    (machine cs).step (ready .take (takeWords cs (b::witness) src saved width (n+1))) =
      some (ready .take (takeWords cs witness src (b::saved) width n)) := by
  unfold takeWords
  truncate_simp
  simp only [active,bound_at,cells,List.replicate_succ,List.head?_cons,List.tail_cons,Option.map_some,cast_eq,
    Option.isSome_some,Bool.cond_true,read_raw,read_rev,Option.getD_some,set_raw,set_rev,set_horner]
  exact congrArg
    (fun h => some (ready (.take : Label cs.length) {raw := witness,data := src,reversed := b::saved,horner := h}))
    (change_bound cs width (n+1) (cells n) n rfl)

private theorem take_empty (src saved : List Bool) (width n : Nat) :
    (machine cs).step (ready .take (takeWords cs [] src saved width (n+1))) =
      some (ready .take (takeWords cs [] src saved width n)) := by
  unfold takeWords
  truncate_simp
  simp only [active,bound_at,cells,List.replicate_succ,List.head?_cons,List.tail_cons,Option.map_some,
    Option.isSome_some,Bool.cond_true,read_raw,List.head?_nil,List.tail_nil,Option.map_none,
    Option.isSome_none,Bool.cond_false,set_raw,set_horner]
  exact congrArg (fun h => some (ready (.take : Label cs.length) {data := src,reversed := saved,horner := h}))
    (change_bound cs width (n+1) (cells n) n rfl)

private theorem take_last (witness src saved : List Bool) (width : Nat) :
    (machine cs).step (ready .take (takeWords cs witness src saved width 0)) =
      some (ready .discard {raw := witness,data := src,reversed := saved,horner := startHorner cs width}) := by
  unfold takeWords
  truncate_simp
  simp only [active,bound_at,cells,List.replicate_zero,List.head?_nil,List.tail_nil,Option.map_none,
    Option.isSome_none,Bool.cond_false,set_horner,zero_bound]
  have fixed : startHorner cs width (.inr (UnaryHornerTM.finalSlot cs.length false)) = [] := by
    change cells (if UnaryHornerTM.finalSlot cs.length false = false then 0 else 0) = []
    simp [cells]
  have update : Function.update (startHorner cs width) (.inr (UnaryHornerTM.finalSlot cs.length false)) [] =
      startHorner cs width := fixed ▸ Function.update_eq_self _ _
  exact congrArg
    (fun h => some (ready (.discard : Label cs.length) {raw := witness,data := src,reversed := saved,horner := h})) update

private theorem take_run (witness src saved : List Bool) (width n : Nat) :
    Runs cs (ready .take (takeWords cs witness src saved width n))
      (ready .discard {raw := witness.drop n,data := src,reversed := (witness.take n).reverse++saved,horner := startHorner cs width}) (n+1) := by
  induction n generalizing witness saved with
  | zero => exact one cs (take_last cs witness src saved width)
  | succ n ih =>
    cases witness with
    | nil =>
      simpa only [List.take_nil,List.drop_nil,List.reverse_nil,List.nil_append,Nat.add_comm 1 (n+1)] using
        follow cs (one cs (take_empty cs src saved width n)) (ih [] saved)
    | cons b tail =>
      simpa only [List.take_succ_cons,List.drop_succ_cons,List.reverse_cons,List.append_assoc,
        List.singleton_append,List.nil_append,Nat.add_comm 1 (n+1)] using
        follow cs (one cs (take_cell cs tail src saved b width n)) (ih tail (b::saved))

private theorem discard_cell (witness src saved : List Bool) (b : Bool) (width : Nat) :
    (machine cs).step (ready .discard {raw := b::witness,data := src,reversed := saved,horner := startHorner cs width}) =
      some (ready .discard {raw := witness,data := src,reversed := saved,horner := startHorner cs width}) := by
  truncate_simp
  rfl

private theorem discard_last (src saved : List Bool) (width : Nat) :
    (machine cs).step (ready .discard {data := src,reversed := saved,horner := startHorner cs width}) =
      some (ready .restoreWitness {data := src,reversed := saved,horner := startHorner cs width}) := by
  truncate_simp
  rfl

private theorem discard_run (witness src saved : List Bool) (width : Nat) :
    Runs cs (ready .discard {raw := witness,data := src,reversed := saved,horner := startHorner cs width})
      (ready .restoreWitness {data := src,reversed := saved,horner := startHorner cs width}) (witness.length+1) := by
  induction witness with
  | nil => exact one cs (discard_last cs src saved width)
  | cons b tail ih =>
    simpa only [List.length_cons,Nat.add_comm 1 (tail.length+1)] using
      follow cs (one cs (discard_cell cs tail src saved b width)) ih

private theorem restoreWitness_cell (witness src saved : List Bool) (b : Bool) (width : Nat) :
    (machine cs).step (ready .restoreWitness {raw := witness,data := src,reversed := b::saved,horner := startHorner cs width}) =
      some (ready .restoreWitness {raw := b::witness,data := src,reversed := saved,horner := startHorner cs width}) := by
  truncate_simp
  rfl

private theorem restoreWitness_last (witness src : List Bool) (width : Nat) :
    (machine cs).step (ready .restoreWitness {raw := witness,data := src,horner := startHorner cs width}) =
      some (ready .clearBase {raw := witness,data := src,horner := startHorner cs width}) := by
  truncate_simp
  rfl

private theorem restoreWitness_run (witness src saved : List Bool) (width : Nat) :
    Runs cs (ready .restoreWitness {raw := witness,data := src,reversed := saved,horner := startHorner cs width})
      (ready .clearBase {raw := saved.reverse++witness,data := src,horner := startHorner cs width}) (saved.length+1) := by
  induction saved generalizing witness with
  | nil => exact one cs (restoreWitness_last cs witness src width)
  | cons b saved ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      Nat.add_comm 1 (saved.length+1)] using follow cs (one cs (restoreWitness_cell cs witness src saved b width)) (ih (b::witness))

private theorem clearBase_cell (witness src : List Bool) (width : Nat) :
    (machine cs).step (ready .clearBase {raw := witness,data := src,horner := startHorner cs (width+1)}) =
      some (ready .clearBase {raw := witness,data := src,horner := startHorner cs width}) := by
  truncate_simp
  have placed : Function.update (startHorner cs (width+1)) (.inl false) (cells width) =
      startHorner cs width := by
    funext k
    rcases k with (k | k) <;> cases k <;> rfl
  exact congrArg (fun h => some (ready (.clearBase : Label cs.length) {raw := witness,data := src,horner := h})) placed

private theorem pack_inj : Function.Injective (packPhase cs.length).slot := fun _ _ eq => Sum.inl.inj eq

private theorem clearBase_last (witness src : List Bool) :
    (machine cs).step (ready .clearBase {raw := witness,data := src,horner := startHorner cs 0}) =
      some (StackPhaseLink.image (packPhase cs.length) (fun _ => []) (RankWitnessPackTM.start src witness)) := by
  let T := StackPhaseLink.place (packPhase cs.length) (fun _ => []) (RankWitnessPackTM.start src witness).stk
  have placed : T = tapes {raw := witness,data := src} := by
    apply StackPhaseLink.place_agrees _ (pack_inj cs)
    · intro k
      cases k <;> rfl
    · intro k outside
      rcases k with (k | (_ | k))
      · exact False.elim (outside ⟨k,rfl⟩)
      · rfl
      · rfl
  truncate_simp
  change some (⟨some (.pack .scan : Label cs.length),none,
    tapes {raw := witness,data := src,horner := Function.update (startHorner cs 0) (.inl false) []}⟩ : Cfg cs.length) =
    some (⟨some (.pack .scan : Label cs.length),none,T⟩ : Cfg cs.length)
  have empty : Function.update (startHorner cs 0) (.inl false) [] = (fun _ => []) := by
    funext k
    rcases k with (k | k) <;> cases k <;> rfl
  exact congrArg (fun t => some (TM2.Cfg.mk (some (.pack .scan : Label cs.length)) none t))
    ((congrArg (fun h => tapes {raw := witness,data := src,horner := h}) empty).trans placed.symm)

private theorem clearBase_run (witness src : List Bool) (width : Nat) :
    Runs cs (ready .clearBase {raw := witness,data := src,horner := startHorner cs width})
      (StackPhaseLink.image (packPhase cs.length) (fun _ => []) (RankWitnessPackTM.start src witness)) (width+1) := by
  induction width with
  | zero => exact one cs (clearBase_last cs witness src)
  | succ n ih =>
    simpa only [Nat.add_comm 1 (n+1)] using follow cs (one cs (clearBase_cell cs witness src n)) ih

private theorem start (bits : List Bool) :
    initList (machine cs) bits = ready .unary {raw := bits,horner := startHorner cs 0} := by
  refine congrArg (TM2.Cfg.mk (some (.unary : Label cs.length)) none) ?_
  funext k
  rcases k with (k | (_ | k))
  · cases k <;> rfl
  · rfl
  · rcases k with (k | k) <;> cases k <;> rfl

private theorem finish (bits : List Bool) :
    (machine cs).step (StackPhaseLink.image (packPhase cs.length) (fun _ => [])
      (haltList RankWitnessPackTM.machine bits)) = some (haltList (machine cs) bits) := by
  refine congrArg (fun t => some (TM2.Cfg.mk (none : Option (Label cs.length)) none t)) ?_
  apply StackPhaseLink.place_agrees _ (pack_inj cs)
  · intro k
    cases k <;> rfl
  · intro k outside
    exact BitMachineCompose.halt_else (machine cs) bits (fun eq => outside ⟨.output,eq.symm⟩)

open Polynomial in
/-- A polynomial bound on the original input determines the exact
prefix of the witness passed on to the verifier. The ordinary machine
computes the bound by unary Horner evaluation and discards the rest. -/
noncomputable def run_truncate (p : Polynomial Nat) (src witness : List Bool) :
    let cs := UnaryHornerTM.coefficientsOf p
    TM2OutputsInTime (machine cs) (packWitness src witness)
      (some (packWitness src (witness.take (p.eval src.length))))
      ((UnaryHornerTM.clockPolynomial cs 0).eval src.length + 7*src.length + p.eval src.length+witness.length+12) := by
  let cs := UnaryHornerTM.coefficientsOf p
  let n := src.length
  let m := p.eval n
  let yes := witness.take m
  let no := witness.drop m
  have read := unary_run cs (src++witness) n 0
  have first : Runs cs (initList (machine cs) (packWitness src witness))
      (ready .split {raw := src++witness,count := cells n,horner := startHorner cs n}) (n+1) := by
    rw [start]
    simpa only [packWitness,RankVerifierTM.pack,ThresholdEncoding.unary,List.append_assoc,List.singleton_append,
      List.cons_append,List.nil_append,Nat.zero_add,cells,n,List.replicate_zero] using read
  have split := split_run cs src witness [] n
  have restore := restoreData_run cs witness src.reverse [] n
  simp only [List.append_nil] at split
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at restore
  have eval := StackPhaseLink.embed_run (hornerPhase cs.length) (horner_inj cs) (fun _ => rfl)
    (tapes (frame witness src)) (UnaryHornerTM.instructions cs) (instructions cs) (fun _ => rfl)
    (UnaryHornerTM.run_polynomial p n)
  have cut := take_run cs witness src [] n m
  simp only [List.append_nil] at cut
  have put := restoreWitness_run cs [] src yes.reverse n
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at put
  have pack := StackPhaseLink.embed_run (packPhase cs.length) (pack_inj cs) (fun _ => rfl)
    (fun _ => []) RankWitnessPackTM.instructions (instructions cs) (fun _ => rfl) (RankWitnessPackTM.run_pack src yes)
  have all := follow cs (follow cs (follow cs (follow cs (follow cs (follow cs (follow cs (follow cs (follow cs (follow cs
    first split) restore) eval) (one cs (to_take cs witness src n m))) cut)
      (discard_run cs no src yes.reverse n)) put) (clearBase_run cs yes src n)) pack)
        (one cs (finish cs (packWitness src yes)))
  have w : yes.length+no.length = witness.length := by
    simpa only [List.length_append,yes,no] using congrArg List.length (List.take_append_drop m witness)
  have ticks : (n+1)+(src.length+1)+(src.length+1)+(UnaryHornerTM.clockPolynomial cs 0).eval n+1+
      (m+1)+(no.length+1)+(yes.length+1)+(n+1)+RankWitnessPackTM.timeBound src.length+1 =
      (UnaryHornerTM.clockPolynomial cs 0).eval src.length+7*src.length+p.eval src.length+witness.length+12 := by
    unfold RankWitnessPackTM.timeBound
    dsimp only [n,m]
    omega
  have done : Runs cs (initList (machine cs) (packWitness src witness))
      (haltList (machine cs) (packWitness src yes))
      ((UnaryHornerTM.clockPolynomial cs 0).eval src.length+7*src.length+p.eval src.length+witness.length+12) :=
    ticks ▸ all
  exact Classical.choice done

end NPOracle.WitnessTruncateTM
