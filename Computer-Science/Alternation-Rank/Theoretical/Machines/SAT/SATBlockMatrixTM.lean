import Theoretical.Machines.SAT.SATBlockMatrixCut

namespace NPOracle.SATBlockMatrixTM

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks

noncomputable section

private def fields (random traces witnesses choice mask candidate : List Bool) : Fields
  | .random => random
  | .traces => traces
  | .witnesses => witnesses
  | .choice => choice
  | .mask => mask
  | .candidate => candidate

private def loadTime (s : Layout) := 2 * (s.tapeSize + s.shifts * s.slots + s.shifts + s.slots) + 15

private theorem load_fields (G R : Generator) (s : Layout) (word first random traces witnesses choice mask candidate : List Bool)
    (a : random.length = s.tapeSize) (b : traces.length = s.shifts * s.slots)
    (c : choice.length = s.shifts) (d : mask.length = s.slots) :
    RunsIn G R (start G R s word first (random ++ (traces ++ witnesses)) (choice ++ (mask ++ candidate)))
      (done G R s word first .mask (fields random traces witnesses choice mask candidate) (fun _ => 0)) (loadTime s) := by
  let x₀ := raw (random ++ (traces ++ witnesses)) (choice ++ (mask ++ candidate))
  let n₀ := widths s
  let x₁ := move x₀ .random random (traces ++ witnesses)
  let n₁ := Function.update n₀ Cut.random 0
  let x₂ := move x₁ .traces traces witnesses
  let n₂ := Function.update n₁ Cut.traces 0
  let x₃ := move x₂ .choice choice (mask ++ candidate)
  let n₃ := Function.update n₂ Cut.choice 0
  have h₁ := run_cut G R s word first .random x₀ n₀ random (traces ++ witnesses) rfl rfl a
  have h₂ := run_cut G R s word first .traces x₁ n₁ traces witnesses rfl rfl b
  have h₃ := run_cut G R s word first .choice x₂ n₂ choice (mask ++ candidate) rfl rfl c
  have h₄ := run_cut G R s word first .mask x₃ n₃ mask candidate rfl rfl d
  have next₁ : (machine G R).step (done G R s word first .random x₁ n₁) =
      some (ready G R s word first .traces x₁ n₁) := rfl
  have next₂ : (machine G R).step (done G R s word first .traces x₂ n₂) =
      some (ready G R s word first .choice x₂ n₂) := rfl
  have next₃ : (machine G R).step (done G R s word first .choice x₃ n₃) =
      some (ready G R s word first .mask x₃ n₃) := rfl
  have pre := follow G R (follow G R (follow G R (follow G R h₁ (one G R next₁)) h₂) (one G R next₂)) h₃
  have run := follow G R (follow G R pre (one G R next₃)) h₄
  have complete : move x₃ .mask mask candidate = fields random traces witnesses choice mask candidate := by
    funext k; cases k <;> rfl
  have empty : Function.update n₃ Cut.mask 0 = fun _ => 0 := by funext k; cases k <;> rfl
  have clock : 2 * n₀ .random + 3 + 1 + (2 * n₁ .traces + 3) + 1 + (2 * n₂ .choice + 3) + 1 +
      (2 * n₃ .mask + 3) = loadTime s := by
    change 2 * s.tapeSize + 3 + 1 + (2 * (s.shifts * s.slots) + 3) + 1 + (2 * s.shifts + 3) + 1 +
      (2 * s.slots + 3) = _
    unfold loadTime
    omega
  rw [complete, empty, clock] at run
  exact run

private theorem core_inj (G R : Generator) : Function.Injective (corePhase G R).slot := fun _ _ => Sum.inl.inj

private theorem enter (G R : Generator) (s : Layout) (word first : List Bool) (x : Fields) :
    let t := bank G R s word first x (fun _ => 0)
    (machine G R).step (done G R s word first .mask x (fun _ => 0)) =
      some (StackPhaseLink.image (corePhase G R) t (table G R s word first x)) := by
  let t := bank G R s word first x (fun _ => 0)
  have same : StackPhaseLink.place (corePhase G R) t (table G R s word first x).stk = t := by
    apply StackPhaseLink.place_agrees _ (core_inj G R)
    · exact fun _ => rfl
    · exact fun _ _ => rfl
  exact congrArg (fun u => some (⟨some (.inr (.inl (Core G R).main)),.inr (Core G R).initialState,u⟩ :
    Cfg G R)) same.symm

private theorem split_bits {m n : Nat} (x : Transcript (m + n)) :
    List.ofFn x = List.ofFn (readPair (m := m) (n := n) x).1 ++ List.ofFn (readPair (m := m) (n := n) x).2 := by
  rw [List.ofFn_add]
  rfl

open Polynomial in
private theorem eval_time (G R : Generator) (coins calls : Polynomial Nat) (n : Nat) :
    (timeBound G R coins calls).eval n = loadTime (uniformLayout G coins calls n) +
      1 + (SATTableMatrixTM.timeBound G R coins calls).eval n + 1 := by
  simp only [timeBound, loadTime, Layout.shifts, Layout.tapeSize, Layout.slots, Layout.copies,
    Layout.half, uniformLayout, eval_add, eval_mul, eval_C]
  omega

/-- Direct input of all three quantified strings. Only lengths are supplied
in unary alongside the four unprocessed bit strings. -/
theorem run_matrix (G R : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (out : Output s),
    (∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a]) →
    ∀ (first : Transcript s.firstSize) (second : Transcript s.secondSize) (third : Transcript s.thirdSize),
    ∃ c : Cfg G R, Nonempty (EvalsToInTime (machine G R).step
      (start G R s word (List.ofFn first) (List.ofFn second) (List.ofFn third))
      (some c) ((timeBound G R coins calls).eval word.length)) ∧ c.l = none ∧
      c.stk (answerTape G R) = [check s (uniformQuery G coins calls word) out first second third] := by
  dsimp only
  intro out output first second third
  let s := uniformLayout G coins calls word.length
  let randomRest := readPair (m := s.tapeSize) (n := s.shifts * s.slots + s.shifts * (s.slots * s.witness)) second
  let tables := readPair (m := s.shifts * s.slots) (n := s.shifts * (s.slots * s.witness)) randomRest.2
  let choice := readPair (m := s.shifts) (n := s.slots + s.witness) third
  let response := readPair (m := s.slots) (n := s.witness) choice.2
  let x := fields (List.ofFn randomRest.1) (List.ofFn tables.1) (List.ofFn tables.2)
    (List.ofFn choice.1) (List.ofFn response.1) (List.ofFn response.2)
  let f := List.ofFn first
  have secondWord : List.ofFn second = List.ofFn randomRest.1 ++ (List.ofFn tables.1 ++ List.ofFn tables.2) :=
    (split_bits (m := s.tapeSize) (n := s.shifts * s.slots + s.shifts * (s.slots * s.witness)) second).trans
      (congrArg (List.ofFn randomRest.1 ++ ·) (split_bits (m := s.shifts * s.slots)
        (n := s.shifts * (s.slots * s.witness)) randomRest.2))
  have thirdWord : List.ofFn third = List.ofFn choice.1 ++ (List.ofFn response.1 ++ List.ofFn response.2) :=
    (split_bits (m := s.shifts) (n := s.slots + s.witness) third).trans
      (congrArg (List.ofFn choice.1 ++ ·) (split_bits (m := s.slots) (n := s.witness) choice.2))
  have prep := load_fields G R s word f (List.ofFn randomRest.1) (List.ofFn tables.1) (List.ofFn tables.2)
    (List.ofFn choice.1) (List.ofFn response.1) (List.ofFn response.2)
    List.length_ofFn List.length_ofFn List.length_ofFn List.length_ofFn
  rw [← secondWord, ← thirdWord] at prep
  have switch := enter G R s word f x
  obtain ⟨d,checked,stop,bit⟩ := SATTableMatrixTM.run_matrix G R coins calls word out output first second third
  let work := bank G R s word f x (fun _ => 0)
  have checkRun := StackPhaseLink.embed_run (corePhase G R) (core_inj G R) (fun _ => rfl) work
    (SATTableMatrixTM.instructions G R) (instructions G R) (fun _ => rfl) checked
  let result := StackPhaseLink.place (corePhase G R) work d.stk
  let done : Cfg G R := ⟨none,.inl {},result⟩
  have finish : (machine G R).step (StackPhaseLink.image (corePhase G R) work d) = some done := by
    change TM2.step (instructions G R) (StackPhaseLink.image (corePhase G R) work d) = some done
    unfold StackPhaseLink.image
    rw [stop]
    rfl
  have all := follow G R (follow G R (follow G R prep (one G R switch)) checkRun) (one G R finish)
  rw [eval_time]
  have same : result (answerTape G R) = d.stk (SATTableMatrixTM.answerTape G R) :=
    StackPhaseLink.place_here (corePhase G R) (core_inj G R) work d.stk (SATTableMatrixTM.answerTape G R)
  exact ⟨done,all,rfl,same.trans bit⟩

end

end NPOracle.SATBlockMatrixTM
