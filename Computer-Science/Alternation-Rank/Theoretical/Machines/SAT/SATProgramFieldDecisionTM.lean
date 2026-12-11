import Theoretical.Machines.SAT.SATProgramFieldDecisionTMModel
import Theoretical.Machines.SAT.SATProgramFrameTM
import Theoretical.Machines.SAT.SATGeneratedDecisionTM

namespace NPOracle.SATProgramFieldDecisionTM

open Turing StateTransition SATQueryCertificate

noncomputable section

private abbrev step (G : Generator) : Cfg G → Option (Cfg G) := TM2.step (instructions G)
private abbrev RunsIn (G : Generator) (a b : Cfg G) (n : Nat) := Nonempty (EvalsToInTime (step G) a (some b) n)

private theorem one (G : Generator) {a b : Cfg G} (h : step G a = some b) : RunsIn G a b 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩
private theorem follow (G : Generator) {a b c : Cfg G} {m n : Nat} (h : RunsIn G a b m) (g : RunsIn G b c n) :
    RunsIn G a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (step G) m n a b (some c) h g⟩

private theorem frame_injective (G : Generator) : Function.Injective (framePhase G).slot := by
  intro x y h
  cases h
  rfl

private theorem decide_injective (G : Generator) : Function.Injective (decidePhase G).slot := by
  intro x y h
  change decideSlot G x = decideSlot G y at h
  by_cases hx : x = decisionInput G <;> by_cases hy : y = decisionInput G
  · exact hx.trans hy.symm
  · simp [decideSlot,hx,hy] at h
  · simp [decideSlot,hx,hy] at h
  · simpa [decideSlot,hx,hy] using h

private def frameTapes (G : Generator) (rest bits : List Bool) : Tapes G :=
  StackPhaseLink.place (framePhase G) (blank G) (SATProgramFrameTM.final rest bits).stk

private theorem Init_source (M : FinTM2) (w : List (M.Γ M.k₀)) : (initList M w).stk M.k₀ = w := by simp [initList]
private theorem Init_other (M : FinTM2) (w : List (M.Γ M.k₀)) (k : M.K) (hne : k ≠ M.k₀) :
    (initList M w).stk k = [] := by simp [initList,hne]
private theorem cast_roundtrip {A B C : Type} (first : A = B) (second : B = C) (back : A = C) (w : List C) :
    cast (congrArg List second) (cast (congrArg List first) (cast (congrArg List back.symm) w)) = w := by
  cases first
  cases second
  rfl
private theorem cast_nil {A B : Type} (h : A = B) : cast (congrArg List h) ([] : List A) = [] := by
  subst B
  rfl
private theorem move_tape {K : Type} {Γ : K → Type} {a b : K} (loc : a = b) (t : ∀ k : K, List (Γ k)) :
    cast (congrArg (fun k => List (Γ k)) loc) (t a) = t b := by
  cases loc
  rfl

private theorem enter (G : Generator) (rest bits : List Bool) :
    step G (StackPhaseLink.image (framePhase G) (blank G) (SATProgramFrameTM.final rest bits)) =
      some (StackPhaseLink.image (decidePhase G) (frameTapes G rest bits)
        (initList (SATGeneratedDecisionTM.machine G) (SATGeneratedDecisionTM.inputBits G bits))) := by
  let M := SATGeneratedDecisionTM.machine G
  let input := SATGeneratedDecisionTM.inputBits G bits
  have tapes := StackPhaseLink.place_agrees (decidePhase G) (decide_injective G) (frameTapes G rest bits)
    (frameTapes G rest bits) (initList M input).stk
    (fun k => by
      by_cases source : k = M.k₀
      · subst k
        have location : (decidePhase G).slot M.k₀ = .inl .output := by
          change decideSlot G (decisionInput G) = _
          simp [decideSlot]
        let align := Equiv.cast (congrArg (fun k : Stack G => List (Alphabet G k)) location)
        have word : frameTapes G rest bits (.inl .output) = bits :=
          StackPhaseLink.place_here (framePhase G) (frame_injective G) _ _ .output
        have stored : align (frameTapes G rest bits ((decidePhase G).slot M.k₀)) = bits :=
          (move_tape location _).trans word
        have transported : align (StackPhaseLink.encodeTape (decidePhase G) M.k₀ input) = bits :=
          cast_roundtrip ((decidePhase G).alphabet M.k₀) (congrArg (Alphabet G) location) G.inputBool bits
        have collected := align.injective (stored.trans transported.symm)
        exact collected.trans (congrArg (StackPhaseLink.encodeTape (decidePhase G) M.k₀) (Init_source M input)).symm
      · have missing : k ≠ decisionInput G := source
        have place : (decidePhase G).slot k = .inr k := by simp [decidePhase,decideSlot,missing]
        have unfilled : frameTapes G rest bits ((decidePhase G).slot k) = [] :=
          StackPhaseLink.place_other (framePhase G) _ _ _ (by rw [place]; rintro ⟨j,e⟩; cases e)
        have empty := (congrArg (StackPhaseLink.encodeTape (decidePhase G) k) (Init_other M input k source)).trans
          (cast_nil ((decidePhase G).alphabet k))
        exact unfilled.trans empty.symm)
    (fun _ _ => rfl)
  unfold StackPhaseLink.image
  rw [tapes]
  rfl

/-- Select one program directly from the raw field stream and test its SAT
query on the supplied history. The input field suffix is still on tape
after the local decision. The exponential clock includes both the assembly
and the actual execution of the interpreted program. -/
theorem run_selected_decision (G : Generator) (i : Nat) (raw program suffix history : List Bool)
    (selected : SATProgramFrameTM.select i raw = some (program,suffix)) :
    let input := frame program history
    ∃ c : Cfg G, Nonempty (EvalsToInTime (machine G).step (start G raw history i) (some c)
      (SATProgramFrameTM.timeBound raw history + 2 ^ (SATGeneratedDecisionTM.exponent G).eval input.length + 2)) ∧
      c.l = none ∧ c.stk (.inl .source) = suffix ∧
      c.stk (.inr (.inr .answer)) = [decideWord (G.generate input)] := by
  let input := frame program history
  have selectedRun := SATProgramFrameTM.run_selected i raw program suffix history selected
  have first := StackPhaseLink.embed_run (framePhase G) (frame_injective G) (fun _ => rfl) (blank G)
    SATProgramFrameTM.instructions (instructions G) (fun _ => rfl) selectedRun
  have hand := one G (enter G suffix input)
  obtain ⟨r,actual,stop,_,out⟩ := SATGeneratedDecisionTM.run_generated_exponential G input
  have search := StackPhaseLink.embed_run (decidePhase G) (decide_injective G) (fun _ => rfl) (frameTapes G suffix input)
    (SATGeneratedDecisionTM.instructions G) (instructions G) (fun _ => rfl) actual
  let tapes := StackPhaseLink.place (decidePhase G) (frameTapes G suffix input) r.stk
  let done : Cfg G := ⟨none,.inr r.var,tapes⟩
  have exit : step G (StackPhaseLink.image (decidePhase G) (frameTapes G suffix input) r) = some done := by
    unfold StackPhaseLink.image
    rw [stop]
    rfl
  have whole := follow G (follow G (follow G first hand) search) (one G exit)
  have clock (a b : Nat) : a+1+b+1 = a+b+2 := by omega
  rw [clock] at whole
  have retained : done.stk (.inl .source) = suffix := by
    refine (StackPhaseLink.place_other (decidePhase G) _ _ _ ?_).trans ?_
    · rintro ⟨k,e⟩
      change decideSlot G k = .inl .source at e
      unfold decideSlot at e
      split at e <;> cases e
    · exact StackPhaseLink.place_here (framePhase G) (frame_injective G) _ _ .source
  have answer : done.stk (.inr (.inr .answer)) = [decideWord (G.generate input)] :=
    (StackPhaseLink.place_here (decidePhase G) (decide_injective G) _ _ (.inr .answer)).trans out
  exact ⟨done,whole,rfl,retained,answer⟩

/-- A missing program selection halts in the framing stage, leaving the
SAT decision tape empty. -/
theorem run_bad_selection (G : Generator) (i : Nat) (raw history : List Bool)
    (absent : SATProgramFrameTM.select i raw = none) :
    ∃ c : Cfg G, Nonempty (EvalsToInTime (machine G).step (start G raw history i) (some c) (3*raw.length+3)) ∧
      c.l = none ∧ c.stk (.inr (.inr .answer)) = [] := by
  obtain ⟨r,prepare,stop,bad,_⟩ := SATProgramFrameTM.run_missing_selection i raw history absent
  have phase := StackPhaseLink.embed_run (framePhase G) (frame_injective G) (fun _ => rfl) (blank G)
    SATProgramFrameTM.instructions (instructions G) (fun _ => rfl) prepare
  let t := StackPhaseLink.place (framePhase G) (blank G) r.stk
  let done : Cfg G := ⟨none,.inl r.var,t⟩
  have finish : step G (StackPhaseLink.image (framePhase G) (blank G) r) = some done := by
    unfold StackPhaseLink.image
    rw [stop]
    change some (TM2.stepAux (instructions G (handoff G)) (.inl r.var) t) = some done
    simp [instructions,handoff,TM2.stepAux,framePhase,done]
    exact bad
  have run := follow G phase (one G finish)
  have answer : done.stk (.inr (.inr .answer)) = [] :=
    StackPhaseLink.place_other (framePhase G) _ _ _ (by rintro ⟨k,e⟩; cases e)
  exact ⟨done,run,rfl,answer⟩

end

end NPOracle.SATProgramFieldDecisionTM
