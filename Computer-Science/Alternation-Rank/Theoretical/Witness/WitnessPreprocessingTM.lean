import Theoretical.Witness.WitnessPreprocessingTMModel
import Theoretical.Machines.BitOracle.BitMachineCompose
import Theoretical.Rank.RankWitnessPackTM

namespace NPOracle.WitnessPreprocessingTM

open Turing StateTransition ThresholdEncoding NondeterministicTime

variable {A : FinTM2} {input : A.Γ A.k₀ ≃ Bool} {output : A.Γ A.k₁ ≃ Bool}

abbrev Runs (input : A.Γ A.k₀ ≃ Bool) (output : A.Γ A.k₁ ≃ Bool) (a b : Cfg A) (n : Nat) :=
  Nonempty (EvalsToInTime (machine A input output).step a (some b) n)

theorem one {a b : Cfg A} (h : (machine A input output).step a = some b) : Runs input output a b 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩

theorem follow {a b c : Cfg A} {p q : Nat} (h : Runs input output a b p) (k : Runs input output b c q) :
    Runs input output a c (p+q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine A input output).step p q _ _ _ h k⟩

private abbrev Bank := (k : A.K) → List (A.Γ k)

private theorem update_raw (raw rev : List Bool) (width : List Unit) (buf : List Bool) (red : Bank (A := A))
    (new : List Bool) :
    Function.update (tapes A raw rev width buf red) (.inl .raw) new = tapes A new rev width buf red := by
  funext k
  rcases k with (w | a)
  · cases w <;> rfl
  · rfl

private theorem update_rev (raw rev : List Bool) (width : List Unit) (buf : List Bool) (red : Bank (A := A))
    (new : List Bool) :
    Function.update (tapes A raw rev width buf red) (.inl .reversed) new = tapes A raw new width buf red := by
  funext k
  rcases k with (w | a)
  · cases w <;> rfl
  · rfl

private theorem update_width (raw rev : List Bool) (width : List Unit) (buf : List Bool) (red : Bank (A := A))
    (new : List Unit) :
    Function.update (tapes A raw rev width buf red) (.inl .width) new = tapes A raw rev new buf red := by
  funext k
  rcases k with (w | a)
  · cases w <;> rfl
  · rfl

private theorem update_buf (raw rev : List Bool) (width : List Unit) (buf : List Bool) (red : Bank (A := A))
    (new : List Bool) :
    Function.update (tapes A raw rev width buf red) (.inl .processed) new = tapes A raw rev width new red := by
  funext k
  rcases k with (w | a)
  · cases w <;> rfl
  · rfl

private theorem update_input (raw rev : List Bool) (old new : List (A.Γ A.k₀)) :
    Function.update (tapes A raw rev [] [] (initList A old).stk) (.inr A.k₀) new =
      tapes A raw rev [] [] (initList A new).stk := by
  funext k
  rcases k with (w | a)
  · rw [Function.update_of_ne Sum.inl_ne_inr]
    cases w <;> rfl
  · by_cases e : a = A.k₀
    · subst a
      rw [Function.update_self]
      exact (BitMachineCompose.init_at A new).symm
    · rw [Function.update_of_ne (fun h => e (Sum.inr.inj h))]
      exact (BitMachineCompose.init_else A old e).trans (BitMachineCompose.init_else A new e).symm

private theorem update_output (raw rev : List Bool) (old new : List (A.Γ A.k₁)) :
    Function.update (tapes A raw rev [] [] (haltList A old).stk) (.inr A.k₁) new =
      tapes A raw rev [] [] (haltList A new).stk := by
  funext k
  rcases k with (w | a)
  · rw [Function.update_of_ne Sum.inl_ne_inr]
    cases w <;> rfl
  · by_cases e : a = A.k₁
    · subst a
      rw [Function.update_self]
      exact (BitMachineCompose.halt_at A new).symm
    · rw [Function.update_of_ne (fun h => e (Sum.inr.inj h))]
      exact (BitMachineCompose.halt_else A old e).trans (BitMachineCompose.halt_else A new e).symm

local macro "prep_simp" : tactic =>
  `(tactic| simp only [FinTM2.step,TM2.step,TM2.stepAux,instructions,ready,popBit,bit,jump,Sum.elim_inl,
    Option.map_some,Option.map_none,Option.isSome_some,Option.isSome_none,Option.getD_some,
    Bool.cond_true,Bool.cond_false,List.head?_cons,List.head?_nil,List.tail_cons,List.tail_nil,id_eq])

private theorem width_cons (bits : List Bool) (n : Nat) :
    (machine A input output).step (ready A .readWidth (true::bits) [] (List.replicate n ()) [] (fun _ => [])) =
      some (ready A .readWidth bits [] (List.replicate (n+1) ()) [] (fun _ => [])) := by
  prep_simp
  change some (TM2.Cfg.mk (some (.readWidth : Label A.Λ)) (.inl none : Register A)
    (Function.update (Function.update (tapes A (true::bits) [] (List.replicate n ()) [] (fun _ => [])) (.inl .raw) bits)
      (.inl .width) (()::List.replicate n ()))) = _
  rw [update_raw,update_width,List.replicate_succ]

private theorem width_last (bits : List Bool) (n : Nat) :
    (machine A input output).step (ready A .readWidth (false::bits) [] (List.replicate n ()) [] (fun _ => [])) =
      some (ready A .take bits [] (List.replicate n ()) [] (fun _ => [])) := by
  prep_simp
  change some (TM2.Cfg.mk (some (.take : Label A.Λ)) (.inl none : Register A)
    (Function.update (tapes A (false::bits) [] (List.replicate n ()) [] (fun _ => [])) (.inl .raw) bits)) = _
  rw [update_raw]

private theorem width_run (m n : Nat) (bits : List Bool) :
    Runs input output (ready A .readWidth (List.replicate m true++false::bits) [] (List.replicate n ()) [] (fun _ => []))
      (ready A .take bits [] (List.replicate (n+m) ()) [] (fun _ => [])) (m+1) := by
  induction m generalizing n with
  | zero => exact one (width_last bits n)
  | succ m ih =>
    have step := one (input := input) (output := output) (width_cons (List.replicate m true++false::bits) n)
    have run := follow step (ih (n+1))
    simpa only [List.replicate_succ,List.cons_append,Nat.add_right_comm n 1 m,Nat.add_assoc,
      Nat.add_comm 1 (m+1)] using run

private theorem take_cons (b : Bool) (bits rev : List Bool) (n : Nat) :
    (machine A input output).step (ready A .take (b::bits) rev (List.replicate (n+1) ()) [] (fun _ => [])) =
      some (ready A .take bits (b::rev) (List.replicate n ()) [] (fun _ => [])) := by
  rw [List.replicate_succ]
  prep_simp
  change some (TM2.Cfg.mk (some (.take : Label A.Λ)) (.inl none : Register A)
    (Function.update (Function.update
      (Function.update (tapes A (b::bits) rev (()::List.replicate n ()) [] (fun _ => [])) (.inl .width) (List.replicate n ()))
      (.inl .raw) bits) (.inl .reversed) (b::rev))) = _
  rw [update_width,update_raw,update_rev]

private theorem take_last (bits rev : List Bool) :
    (machine A input output).step (ready A .take bits rev [] [] (fun _ => [])) =
      some (ready A .load bits rev [] [] (fun _ => [])) := by
  prep_simp
  change some (TM2.Cfg.mk (some (.load : Label A.Λ)) (.inl none : Register A)
    (Function.update (tapes A bits rev [] [] (fun _ => [])) (.inl .width) [])) = _
  rw [update_width]

private theorem take_run (src witness rev : List Bool) :
    Runs input output (ready A .take (src++witness) rev (List.replicate src.length ()) [] (fun _ => []))
      (ready A .load witness (src.reverse++rev) [] [] (fun _ => [])) (src.length+1) := by
  induction src generalizing rev with
  | nil => exact one (take_last witness rev)
  | cons b src ih =>
    simpa only [List.length_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      Nat.add_comm 1 (src.length+1)] using follow (one (take_cons b (src++witness) rev src.length)) (ih (b::rev))

private def reduceFrame (A : FinTM2) (witness : List Bool) := tapes A witness [] [] [] (fun _ => [])

private theorem reduce_place (witness : List Bool) (t : Bank (A := A)) :
    StackPhaseLink.place (reducePhase A) (reduceFrame A witness) t = tapes A witness [] [] [] t := by
  apply StackPhaseLink.place_agrees _ (fun _ _ eq => Sum.inr.inj eq)
  · intro k
    rfl
  · intro k h
    cases k with
    | inl k => cases k <;> rfl
    | inr k => exact False.elim (h ⟨k,rfl⟩)

private theorem load_cons (b : Bool) (src witness : List Bool) (dst : List (A.Γ A.k₀)) :
    (machine A input output).step (ready A .load witness (b::src) [] [] (initList A dst).stk) =
      some (ready A .load witness src [] [] (initList A (input.symm b::dst)).stk) := by
  prep_simp
  change some (TM2.Cfg.mk (some (.load : Label A.Λ)) (.inl none : Register A)
    (Function.update (Function.update (tapes A witness (b::src) [] [] (initList A dst).stk) (.inl .reversed) src)
      (.inr A.k₀) (input.symm b :: (Function.update (tapes A witness (b::src) [] [] (initList A dst).stk)
        (.inl .reversed) src (.inr A.k₀))))) = _
  rw [update_rev]
  change some (TM2.Cfg.mk (some (.load : Label A.Λ)) (.inl none : Register A)
    (Function.update (tapes A witness src [] [] (initList A dst).stk) (.inr A.k₀)
      (input.symm b :: (initList A dst).stk A.k₀))) = _
  rw [BitMachineCompose.init_at,update_input]

private theorem load_last (witness : List Bool) (dst : List (A.Γ A.k₀)) :
    (machine A input output).step (ready A .load witness [] [] [] (initList A dst).stk) =
      some (StackPhaseLink.image (reducePhase A) (reduceFrame A witness) (initList A dst)) := by
  prep_simp
  change some (TM2.Cfg.mk (some (.reduce A.main : Label A.Λ)) (.inr A.initialState : Register A)
    (Function.update (tapes A witness [] [] [] (initList A dst).stk) (.inl .reversed) [])) = _
  rw [update_rev]
  exact congrArg (fun t => some (TM2.Cfg.mk (some (.reduce A.main : Label A.Λ)) (.inr A.initialState : Register A) t))
    (reduce_place witness _).symm

private theorem load_run (witness src : List Bool) (dst : List (A.Γ A.k₀)) :
    Runs input output (ready A .load witness src [] [] (initList A dst).stk)
      (StackPhaseLink.image (reducePhase A) (reduceFrame A witness) (initList A (src.reverse.map input.symm++dst)))
      (src.length+1) := by
  induction src generalizing dst with
  | nil => exact one (load_last witness dst)
  | cons b src ih =>
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.singleton_append,List.length_cons,Nat.add_comm 1 (src.length+1)] using
      follow (one (load_cons b src witness dst)) (ih (input.symm b::dst))

private theorem save_cons (b : A.Γ A.k₁) (src : List (A.Γ A.k₁)) (witness rev : List Bool) :
    (machine A input output).step (ready A .save witness rev [] [] (haltList A (b::src)).stk) =
      some (ready A .save witness (output b::rev) [] [] (haltList A src).stk) := by
  have reads : tapes A witness rev [] [] (haltList A (b::src)).stk (.inr A.k₁) = b::src :=
    BitMachineCompose.halt_at A _
  prep_simp
  simp only [reads,List.head?_cons,List.tail_cons,Option.map_some,Option.isSome_some,Option.getD_some,Bool.cond_true]
  change some (TM2.Cfg.mk (some (.save : Label A.Λ)) (.inl none : Register A)
    (Function.update (Function.update (tapes A witness rev [] [] (haltList A (b::src)).stk) (.inr A.k₁) src)
      (.inl .reversed) (output b :: Function.update
        (tapes A witness rev [] [] (haltList A (b::src)).stk) (.inr A.k₁) src (.inl .reversed)))) = _
  rw [update_output]
  change some (TM2.Cfg.mk (some (.save : Label A.Λ)) (.inl none : Register A)
    (Function.update (tapes A witness rev [] [] (haltList A src).stk) (.inl .reversed) (output b::rev))) = _
  rw [update_rev]

private theorem save_last (witness rev : List Bool) :
    (machine A input output).step (ready A .save witness rev [] [] (haltList A []).stk) =
      some (ready A .write witness rev [] [] (fun _ => [])) := by
  have reads : tapes A witness rev [] [] (haltList A []).stk (.inr A.k₁) = [] := BitMachineCompose.halt_at A _
  prep_simp
  simp only [reads,List.head?_nil,List.tail_nil,Option.map_none,Option.isSome_none,Bool.cond_false,update_output]
  have empty : (haltList A []).stk = (fun _ => []) := funext (BitMachineCompose.halt_empty A)
  rw [empty]

private theorem save_entry (witness : List Bool) (src : List (A.Γ A.k₁)) :
    (machine A input output).step (StackPhaseLink.image (reducePhase A) (reduceFrame A witness) (haltList A src)) =
      some (ready A .save witness [] [] [] (haltList A src).stk) := by
  let c := haltList A src
  have t := reduce_place witness c.stk
  change some (⟨some (.save : Label A.Λ),.inl none,
    StackPhaseLink.place (reducePhase A) (reduceFrame A witness) c.stk⟩ : Cfg A) = _
  rw [t]
  rfl

private theorem save_run (witness : List Bool) (src : List (A.Γ A.k₁)) (rev : List Bool) :
    Runs input output (ready A .save witness rev [] [] (haltList A src).stk)
      (ready A .write witness ((src.map output).reverse++rev) [] [] (fun _ => [])) (src.length+1) := by
  induction src generalizing rev with
  | nil => exact one (save_last witness rev)
  | cons b src ih =>
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      Nat.add_comm 1 (src.length+1)] using follow (one (save_cons b src witness rev)) (ih (output b::rev))

private theorem write_cons (b : Bool) (witness rev buf : List Bool) :
    (machine A input output).step (ready A .write witness (b::rev) [] buf (fun _ => [])) =
      some (ready A .write witness rev [] (b::buf) (fun _ => [])) := by
  prep_simp
  change some (TM2.Cfg.mk (some (.write : Label A.Λ)) (.inl none : Register A)
    (Function.update (Function.update (tapes A witness (b::rev) [] buf (fun _ => [])) (.inl .reversed) rev)
      (.inl .processed) (b::buf))) = _
  rw [update_rev,update_buf]

private theorem pack_place (z witness : List Bool) :
    StackPhaseLink.place (packPhase A) (fun _ => []) (RankWitnessPackTM.start z witness).stk =
      tapes A witness [] [] z (fun _ => []) := by
  apply StackPhaseLink.place_agrees _ ?_
  · intro k
    cases k <;> rfl
  · intro k h
    cases k with
    | inl k =>
      exfalso
      apply h
      cases k with
      | raw => exact ⟨.output,rfl⟩
      | reversed => exact ⟨.reversed,rfl⟩
      | width => exact ⟨.length,rfl⟩
      | processed => exact ⟨.instanceBits,rfl⟩
    | inr _ => rfl
  · intro k j e
    cases k <;> cases j <;> cases e <;> rfl

private theorem write_last (witness buf : List Bool) :
    (machine A input output).step (ready A .write witness [] [] buf (fun _ => [])) =
      some (StackPhaseLink.image (packPhase A) (fun _ => []) (RankWitnessPackTM.start buf witness)) := by
  prep_simp
  change some (TM2.Cfg.mk (some (.pack .scan : Label A.Λ)) (.inl none : Register A)
    (Function.update (tapes A witness [] [] buf (fun _ => [])) (.inl .reversed) [])) = _
  rw [update_rev]
  exact congrArg (fun t => some (TM2.Cfg.mk (some (.pack .scan : Label A.Λ)) (.inl none : Register A) t))
    (pack_place buf witness).symm

private theorem write_run (witness rev buf : List Bool) :
    Runs input output (ready A .write witness rev [] buf (fun _ => []))
      (StackPhaseLink.image (packPhase A) (fun _ => []) (RankWitnessPackTM.start (rev.reverse++buf) witness))
      (rev.length+1) := by
  induction rev generalizing buf with
  | nil => exact one (write_last witness buf)
  | cons b rev ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,List.nil_append,
      Nat.add_comm 1 (rev.length+1)] using follow (one (write_cons b witness rev buf)) (ih (b::buf))

private theorem pack_inj : Function.Injective (packPhase A).slot := by
  intro k j e
  cases k <;> cases j <;> cases e <;> rfl

private theorem finish (bits : List Bool) :
    (machine A input output).step (StackPhaseLink.image (packPhase A) (fun _ => [])
      (haltList RankWitnessPackTM.machine bits)) = some (haltList (machine A input output) bits) := by
  refine congrArg (fun t => some (TM2.Cfg.mk (none : Option (Label A.Λ)) (.inl none : Register A) t)) ?_
  apply StackPhaseLink.place_agrees _ pack_inj
  · intro k
    cases k with
    | output =>
      exact (BitMachineCompose.halt_at (machine A input output) bits).trans
        (BitMachineCompose.halt_at RankWitnessPackTM.machine bits).symm
    | instanceBits =>
      exact (BitMachineCompose.halt_else (machine A input output) bits (show (Sum.inl Work.processed : Slot A) ≠ .inl .raw by intro e; cases e)).trans
        (BitMachineCompose.halt_else RankWitnessPackTM.machine bits (show RankWitnessPackTM.Stack.instanceBits ≠ .output by decide)).symm
    | reversed =>
      exact (BitMachineCompose.halt_else (machine A input output) bits (show (Sum.inl Work.reversed : Slot A) ≠ .inl .raw by intro e; cases e)).trans
        (BitMachineCompose.halt_else RankWitnessPackTM.machine bits (show RankWitnessPackTM.Stack.reversed ≠ .output by decide)).symm
    | length =>
      exact (BitMachineCompose.halt_else (machine A input output) bits (show (Sum.inl Work.width : Slot A) ≠ .inl .raw by intro e; cases e)).trans
        (BitMachineCompose.halt_else RankWitnessPackTM.machine bits (show RankWitnessPackTM.Stack.length ≠ .output by decide)).symm
  · intro k outside
    exact BitMachineCompose.halt_else (machine A input output) bits (fun e => outside ⟨.output,e.symm⟩)

private theorem start (bits : List Bool) :
    initList (machine A input output) bits = ready A .readWidth bits [] [] [] (fun _ => []) := by
  refine congrArg (TM2.Cfg.mk (some (.readWidth : Label A.Λ)) (.inl none : Register A)) ?_
  funext k
  by_cases e : k = .inl .raw
  · subst k
    exact BitMachineCompose.init_at (machine A input output) bits
  · have blank := BitMachineCompose.init_else (machine A input output) bits e
    refine blank.trans ?_
    cases k with
    | inl k => cases k <;> first | rfl | exact False.elim (e rfl)
    | inr _ => rfl

/-- Polynomial preprocessing changes only the original instance.
The incoming witness remains verbatim at the end of the packed word. -/
noncomputable def run_map_certificate (raw witness mid : List Bool) {p : Nat}
    (run : TM2OutputsInTime A (raw.map input.symm) (some (mid.map output.symm)) p) :
    TM2OutputsInTime (machine A input output) (packWitness raw witness)
      (some (packWitness mid witness)) (p+3*raw.length+5*mid.length+10) := by
  have front := width_run (input := input) (output := output) raw.length 0 (raw++witness)
  simp only [Nat.zero_add,List.replicate_zero] at front
  have take := take_run (input := input) (output := output) raw witness []
  simp only [List.append_nil] at take
  have load := load_run (input := input) (output := output) witness raw.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at load
  have load' : Runs input output (ready A .load witness raw.reverse [] [] (fun _ => [])) _
      (raw.length+1) := (funext (BitMachineCompose.init_empty A)) ▸ load
  have first : Runs input output (initList (machine A input output) (packWitness raw witness))
      (ready A .take (raw++witness) [] (List.replicate raw.length ()) [] (fun _ => [])) (raw.length+1) := by
    rw [start]
    simpa only [packWitness,RankVerifierTM.pack,ThresholdEncoding.unary,List.append_assoc,List.singleton_append,
      List.cons_append,List.nil_append] using front
  have reduced := StackPhaseLink.embed_run (reducePhase A) (fun _ _ e => Sum.inr.inj e) (fun _ => rfl)
    (reduceFrame A witness) A.m (instructions A input output) (fun _ => rfl) ⟨run⟩
  have hand := one (save_entry (input := input) (output := output) witness (mid.map output.symm))
  have out := save_run (input := input) (output := output) witness (mid.map output.symm) []
  have same : (mid.map output.symm).map output = mid := by simp [List.map_map,Function.comp_def]
  simp only [same,List.append_nil,List.length_map] at out
  have wr := write_run (input := input) (output := output) witness mid.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at wr
  have pack := StackPhaseLink.embed_run (packPhase A) pack_inj (fun _ => rfl) (fun _ => [])
    RankWitnessPackTM.instructions (instructions A input output) (fun _ => rfl) (RankWitnessPackTM.run_pack mid witness)
  have total := follow (follow (follow (follow (follow (follow (follow (follow first take) load') reduced) hand) out) wr) pack)
    (one (finish (input := input) (output := output) (packWitness mid witness)))
  have clock (a b p : Nat) : (a+1)+(a+1)+(a+1)+p+1+(b+1)+(b+1)+RankWitnessPackTM.timeBound b+1 =
      p+3*a+5*b+10 := by unfold RankWitnessPackTM.timeBound; omega
  exact Classical.choice (clock _ _ _ ▸ total)

end NPOracle.WitnessPreprocessingTM
