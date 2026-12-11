import Theoretical.Machines.BitOracle.BitOracleAppendInputStep
import Theoretical.Machines.BitOracle.BitMachineComposeBridge

namespace NPOracle.BitOracleAppendInput

open Turing StateTransition

variable {A : BitOracleTime.Machine} {B : FinTM2}
  {input : A.base.Γ A.base.k₀ = Bool} {output : A.base.Γ A.base.k₁ = Bool}
  {postInput : B.Γ B.k₀ = Bool} {postOutput : B.Γ B.k₁ ≃ Bool}
  {oracle : List Bool → Bool}

abbrev Frame (A B : FinTM2) := ∀ k, List (Alphabet A B k)

def asTape {α : Type} (alphabet : α = Bool) (bits : List Bool) : List α :=
  cast (congrArg List alphabet.symm) bits

theorem map_asTape {α : Type} (alphabet : α = Bool) (bits : List Bool) :
    bits.map (Equiv.cast alphabet).symm = asTape alphabet bits := by
  cases alphabet
  simp [asTape]

theorem tape_asTape {α : Type} (alphabet : α = Bool) (tape : List α) :
    asTape alphabet (tape.map (Equiv.cast alphabet)) = tape := by
  cases alphabet
  simp [asTape]

theorem asTape_nil {α : Type} (alphabet : α = Bool) : asTape alphabet [] = [] := by
  cases alphabet
  rfl

theorem at_instruction {c : Cfg A.base B} {l : Label A.base.Λ B.Λ} (whereAt : c.l = some l) :
    (base A.base B input output postInput).step c =
      some (TM2.stepAux (instructions A.base B input output postInput l) c.var c.stk) := by
  obtain ⟨current, reg, tapes⟩ := c
  change current = some l at whereAt
  subst current
  rfl

noncomputable def duplicateEnd (A B : FinTM2) (input : A.Γ A.k₀ = Bool) (bits : List Bool) : Cfg A B :=
  StackPhaseLink.image (duplicatePhase A B input) (fun _ => []) (StackCopyTM.final bits [])

noncomputable def replyEnd (A B : FinTM2) (output : A.Γ A.k₁ = Bool) (postInput : B.Γ B.k₀ = Bool)
    (frame : Frame A B) (answers : List Bool) : Cfg A B :=
  StackPhaseLink.image (replyPhase A B output postInput) frame (StackCopyTM.final answers [])

noncomputable def prependEnd (A B : FinTM2) (postInput : B.Γ B.k₀ = Bool)
    (frame : Frame A B) (bits answers : List Bool) : Cfg A B :=
  StackPhaseLink.image (prependPhase A B postInput) frame (StackCopyTM.final bits answers)

theorem duplicate_start (bits : List Bool) :
    StackPhaseLink.image (duplicatePhase A.base B input) (fun _ => []) (StackCopyTM.start bits []) =
      initList (base A.base B input output postInput) bits := by
  refine congrArg (TM2.Cfg.mk (some (.duplicate .save : Label A.base.Λ B.Λ)) (.inl none : Register A.base B)) ?_
  apply StackPhaseLink.place_agrees _ (duplicate_inj (A := A) (B := B))
  · intro k
    cases k with
    | source => exact BitMachineCompose.init_at (base A.base B input output postInput) bits
    | scratch =>
      have diff : (.inl .scratch : Slot A.base B) ≠ (base A.base B input output postInput).k₀ :=
        fun h => Extra.noConfusion (Sum.inl.inj h)
      exact BitMachineCompose.init_else (base A.base B input output postInput) bits diff
    | target =>
      have diff : (.inr (.inl A.base.k₀) : Slot A.base B) ≠ (base A.base B input output postInput).k₀ :=
        Sum.inr_ne_inl
      exact (BitMachineCompose.init_else (base A.base B input output postInput) bits diff).trans (asTape_nil input).symm
  · intro k outside
    have different : k ≠ (.inl .source : Slot A.base B) := fun h => outside ⟨.source, h.symm⟩
    exact BitMachineCompose.init_else (base A.base B input output postInput) bits different

private theorem world_after_duplicate (bits : List Bool) :
    (duplicateEnd A.base B input bits).stk =
      (StackPhaseLink.image (oraclePhase A.base B) (duplicateEnd A.base B input bits).stk
        (initList A.base (asTape input bits))).stk := by
  symm
  apply StackPhaseLink.place_agrees _ (oracle_inj (A := A) (B := B))
  · intro k
    by_cases hk : k = A.base.k₀
    · subst k
      have lhs := StackPhaseLink.place_here (duplicatePhase A.base B input) (duplicate_inj (A := A) (B := B))
        (fun _ => []) (StackCopyTM.final bits []).stk .target
      have rhs := BitMachineCompose.init_at A.base (asTape input bits)
      change (duplicateEnd A.base B input bits).stk (.inr (.inl A.base.k₀)) =
        (initList A.base (asTape input bits)).stk A.base.k₀
      have append : asTape input (bits ++ []) = asTape input bits := congrArg (asTape input) (List.append_nil bits)
      exact lhs.trans (append.trans rhs.symm)
    · have outside : ¬∃ j, (duplicatePhase A.base B input).slot j = .inr (.inl k) := by
        rintro ⟨j, h⟩
        cases j with
        | source => cases h
        | scratch => cases h
        | target => exact hk ((Sum.inl.inj (Sum.inr.inj h)).symm)
      exact (StackPhaseLink.place_other (duplicatePhase A.base B input) (fun _ => [])
        (StackCopyTM.final bits []).stk (.inr (.inl k)) outside).trans
        (BitMachineCompose.init_else A.base (asTape input bits) hk).symm
  · intro _ _; rfl

theorem enter_oracle (bits : List Bool) :
    Step input output postInput postOutput oracle (duplicateEnd A.base B input bits) =
      some (StackPhaseLink.image (oraclePhase A.base B) (duplicateEnd A.base B input bits).stk
        (initList A.base (asTape input bits))) := by
  rw [ordinary (l := .enterOracle) rfl rfl]
  exact congrArg (fun tape => some (TM2.Cfg.mk (some (.oracle A.base.main : Label A.base.Λ B.Λ))
    (.inr (.inl A.base.initialState) : Register A.base B) tape)) (world_after_duplicate bits)

theorem oracle_other (bits : List Bool) (c : A.base.Cfg) (k : Slot A.base B)
    (h : ¬∃ j, (oraclePhase A.base B).slot j = k) :
    (StackPhaseLink.image (oraclePhase A.base B) (duplicateEnd A.base B input bits).stk c).stk k =
      (duplicateEnd A.base B input bits).stk k :=
  StackPhaseLink.place_other _ _ _ _ h

theorem duplicate_source (bits : List Bool) :
    (duplicateEnd A.base B input bits).stk (.inl .source) = bits :=
  StackPhaseLink.place_here (duplicatePhase A.base B input) (duplicate_inj (A := A) (B := B))
    (fun _ => []) (StackCopyTM.final bits []).stk .source

theorem duplicate_scratch (bits : List Bool) :
    (duplicateEnd A.base B input bits).stk (.inl .scratch) = [] :=
  StackPhaseLink.place_here (duplicatePhase A.base B input) (duplicate_inj (A := A) (B := B))
    (fun _ => []) (StackCopyTM.final bits []).stk .scratch

theorem duplicate_post (bits : List Bool) (k : B.K) :
    (duplicateEnd A.base B input bits).stk (.inr (.inr k)) = [] := by
  apply StackPhaseLink.place_other (duplicatePhase A.base B input) (fun _ => []) (StackCopyTM.final bits []).stk
  rintro ⟨j, h⟩
  cases j <;> cases h

/-- The wrapper uses ordinary controller instructions between embeddings;
they change the control register and leave all tapes intact. -/
theorem enter_reply {c : Cfg A.base B} (whereAt : c.l = some .enterReply) (answers : List Bool)
    (available : c.stk (.inr (.inl A.base.k₁)) = asTape output answers)
    (scratch : c.stk (.inl .scratch) = [])
    (empty : c.stk (.inr (.inr B.k₀)) = []) :
    Step input output postInput postOutput oracle c =
      some (StackPhaseLink.image (replyPhase A.base B output postInput) c.stk (StackCopyTM.start answers [])) := by
  rw [ordinary whereAt rfl, at_instruction whereAt]
  have tapes : StackPhaseLink.place (replyPhase A.base B output postInput) c.stk
      (StackCopyTM.start answers []).stk = c.stk := by
    apply StackPhaseLink.place_agrees _ (reply_inj (A := A) (B := B))
    · intro k
      cases k with
      | source => exact available
      | scratch => exact scratch
      | target => exact empty.trans (asTape_nil postInput).symm
    · intro _ _; rfl
  exact congrArg (fun tape => some (TM2.Cfg.mk (some (.reply .save : Label A.base.Λ B.Λ))
    (.inl none : Register A.base B) tape)) tapes.symm

theorem enter_prepend {c : Cfg A.base B} (whereAt : c.l = some .enterPrepend) (bits answers : List Bool)
    (retained : c.stk (.inl .source) = bits) (scratch : c.stk (.inl .scratch) = [])
    (answersAt : c.stk (.inr (.inr B.k₀)) = asTape postInput answers) :
    Step input output postInput postOutput oracle c =
      some (StackPhaseLink.image (prependPhase A.base B postInput) c.stk (StackCopyTM.start bits answers)) := by
  rw [ordinary whereAt rfl, at_instruction whereAt]
  have tapes : StackPhaseLink.place (prependPhase A.base B postInput) c.stk
      (StackCopyTM.start bits answers).stk = c.stk := by
    apply StackPhaseLink.place_agrees _ (prepend_inj (A := A) (B := B))
    · intro k
      cases k with
      | source => exact retained
      | scratch => exact scratch
      | target => exact answersAt
    · intro _ _; rfl
  exact congrArg (fun tape => some (TM2.Cfg.mk (some (.prepend .save : Label A.base.Λ B.Λ))
    (.inl none : Register A.base B) tape)) tapes.symm

theorem enter_post {c : Cfg A.base B} (whereAt : c.l = some .enterPost) (bits answers : List Bool)
    (inputAt : c.stk (.inr (.inr B.k₀)) = asTape postInput (bits ++ answers))
    (otherClear : ∀ k, k ≠ B.k₀ → c.stk (.inr (.inr k)) = []) :
    Step input output postInput postOutput oracle c =
      some (StackPhaseLink.image (postPhase A.base B) c.stk (initList B (asTape postInput (bits ++ answers)))) := by
  rw [ordinary whereAt rfl, at_instruction whereAt]
  have tapes : StackPhaseLink.place (postPhase A.base B) c.stk (initList B (asTape postInput (bits ++ answers))).stk = c.stk := by
    apply StackPhaseLink.place_agrees _ (post_inj (A := A) (B := B))
    · intro k
      by_cases same : k = B.k₀
      · subst k
        exact inputAt.trans (BitMachineCompose.init_at _ _).symm
      · exact (otherClear k same).trans (BitMachineCompose.init_else _ _ same).symm
    · intro _ _; rfl
  exact congrArg (fun tape => some (TM2.Cfg.mk (some (.post B.main : Label A.base.Λ B.Λ))
    (.inr (.inr B.initialState) : Register A.base B) tape)) tapes.symm

end NPOracle.BitOracleAppendInput
