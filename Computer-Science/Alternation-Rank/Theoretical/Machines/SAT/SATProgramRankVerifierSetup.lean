import Theoretical.Machines.SAT.SATProgramRankVerifierTMModel
import Theoretical.Machines.SAT.SATProgramShapeVerifierTM
import Theoretical.Machines.SAT.SATProgramRawSignsArchive
import Theoretical.Machines.Core.StackSnapshotTM

namespace NPOracle.SATProgramRankVerifierTM

open Turing StateTransition SATQueryCertificate

noncomputable section

set_option maxRecDepth 4096

abbrev Runs (G : Generator) (a b : Cfg G) (n : Nat) :=
  Nonempty (EvalsToInTime (TM2.step (instructions G)) a (some b) n)

theorem one (G : Generator) {a b : Cfg G} (h : TM2.step (instructions G) a = some b) : Runs G a b 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩

theorem follow (G : Generator) {a b c : Cfg G} {m n : Nat} (h : Runs G a b m) (g : Runs G b c n) : Runs G a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (TM2.step (instructions G)) m n a b (some c) h g⟩

theorem weaken (G : Generator) {a b : Cfg G} {m n : Nat} (h : Runs G a b m) (le : m ≤ n) : Runs G a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

theorem shape_inj (G : Generator) : Function.Injective (shapePhase G).slot := fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
theorem signs_inj (G : Generator) : Function.Injective (signsPhase G).slot := fun _ _ h =>
  Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))

private theorem snapshot_inj (G : Generator) (s : Bool) : Function.Injective (copyPhase G s).slot := by
  intro a b h
  cases s <;> cases a <;> cases b <;> rename_i a b <;> cases a <;> cases b <;> cases h <;> rfl

def archive (raw witness : List Bool) : StackSnapshotTM.Bank CopyAlphabet := fun b => if b then witness else raw

def afterShape (G : Generator) (raw witness : List Bool) (c : SATProgramShapeVerifierTM.Cfg) : Tapes G :=
  StackPhaseLink.place (shapePhase G) (saved G raw witness) c.stk

def withWitness (G : Generator) (raw witness : List Bool) (c : SATProgramShapeVerifierTM.Cfg) : Tapes G
  | .inr (.inr (.inr (.inr .witness))) => witness
  | k => afterShape G raw witness c k

def copyClock (L : Nat) := 4*L+7

private theorem shape_native (raw witness : List Bool) (k : SATProgramShapeVerifierTM.Stack) :
    (SATProgramShapeVerifierTM.start raw witness).stk k =
    (match k with | .inl (.inl .source) => raw | .inr (.inr .witness) => witness | _ => []) := by
  unfold SATProgramShapeVerifierTM.start StackPhaseLink.image
  rcases k with ((k|k)|(k|k))
  · have h := StackPhaseLink.place_here SATProgramShapeVerifierTM.shapePhase (fun _ _ e => Sum.inl.inj e)
      (SATProgramShapeVerifierTM.frame witness) (initList ProgramRawShapeTM.machine raw).stk (.inl k)
    cases k <;> exact h
  · have h := StackPhaseLink.place_here SATProgramShapeVerifierTM.shapePhase (fun _ _ e => Sum.inl.inj e)
      (SATProgramShapeVerifierTM.frame witness) (initList ProgramRawShapeTM.machine raw).stk (.inr k)
    cases k <;> exact h
  · exact StackPhaseLink.place_other SATProgramShapeVerifierTM.shapePhase _ _ _ (by rintro ⟨k,e⟩; cases e)
  · cases k <;> exact StackPhaseLink.place_other SATProgramShapeVerifierTM.shapePhase _ _ _ (by rintro ⟨k,e⟩; cases e)

private theorem first_snapshot_start (G : Generator) (raw witness : List Bool) :
    StackPhaseLink.image (copyPhase G false) (saved G raw witness)
      (StackSnapshotTM.ready copySlots (0,false) (archive raw witness) (fun _ => []) (fun _ => [])) = start G raw witness := by
  have h := StackPhaseLink.place_agrees (copyPhase G false) (snapshot_inj G false) (saved G raw witness) (saved G raw witness)
    (StackSnapshotTM.ready copySlots (0,false) (archive raw witness) (fun _ => []) (fun _ => [])).stk
    (fun k => by cases k <;> rename_i b <;> cases b <;> rfl) (fun _ _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem first_snapshot_end (G : Generator) (raw witness : List Bool) :
    StackPhaseLink.image (copyPhase G false) (saved G raw witness)
      (StackSnapshotTM.config copySlots none (archive raw witness) (fun _ => []) (archive raw witness)) =
      ⟨some (control G .beginShape),.inl none,afterShape G raw witness (SATProgramShapeVerifierTM.start raw witness)⟩ := by
  let a := SATProgramShapeVerifierTM.start raw witness
  have put (k : SATProgramShapeVerifierTM.Stack) : afterShape G raw witness a (.inr (.inl k)) = a.stk k :=
    StackPhaseLink.place_here (shapePhase G) (shape_inj G) _ _ k
  have keep (k : Stack G) (h : ¬ ∃ j, (shapePhase G).slot j = k) : afterShape G raw witness a k = saved G raw witness k :=
    StackPhaseLink.place_other (shapePhase G) _ _ k h
  have eq := StackPhaseLink.place_agrees (copyPhase G false) (snapshot_inj G false) (saved G raw witness)
    (afterShape G raw witness a) (StackSnapshotTM.config copySlots none (archive raw witness) (fun _ => []) (archive raw witness)).stk
    (fun k => by cases k with
      | source b => cases b <;> exact keep (.inl (.source _)) (by rintro ⟨j,e⟩; cases e)
      | scratch b => exact keep (.inl (.scratch b)) (by rintro ⟨j,e⟩; cases e)
      | target b => cases b <;> exact (put _).trans (shape_native raw witness _))
    (fun k miss => by
      rcases k with (k|(k|k))
      · exact keep (.inl k) (by rintro ⟨j,e⟩; cases e)
      · rw [put,shape_native]
        rcases k with ((k|k)|(k|k))
        · cases k with
          | source => exact False.elim (miss ⟨.target false,rfl⟩)
          | _ => rfl
        · cases k <;> rfl
        · cases k <;> rfl
        · cases k with
          | witness => exact False.elim (miss ⟨.target true,rfl⟩)
          | _ => rfl
      · exact keep (.inr (.inr k)) (by rintro ⟨j,e⟩; cases e))
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private theorem copied_target (raw witness : List Bool) :
    StackSnapshotTM.targets copySlots (archive raw witness) (fun _ => []) = archive raw witness := by
  funext k
  cases k <;> simp [StackSnapshotTM.targets,copySlots]

private theorem archive_size (raw witness : List Bool) (k : Bool) :
    (archive raw witness k).length ≤ raw.length+witness.length := by cases k <;> simp [archive]

/-- Copy both archived inputs to the shape-verifier stacks. The program
and witness remain available on the source tapes for further checks. -/
theorem prepare_shape (G : Generator) (raw witness : List Bool) :
    Runs G (start G raw witness) (StackPhaseLink.image (shapePhase G) (saved G raw witness)
      (SATProgramShapeVerifierTM.start raw witness)) (copyClock (raw.length+witness.length)) := by
  have copied := StackSnapshotTM.run_snapshot (Γ := CopyAlphabet) copySlots (by decide) false true
    (archive raw witness) (fun _ => []) (raw.length+witness.length) (archive_size raw witness)
  rw [copied_target] at copied
  have lifted := StackPhaseLink.embed_run (copyPhase G false) (snapshot_inj G false) (fun _ => rfl) (saved G raw witness)
    (StackSnapshotTM.instructions (Γ := CopyAlphabet) copySlots) (instructions G) (fun _ => rfl) copied
  rw [first_snapshot_start,first_snapshot_end] at lifted
  have h : TM2.step (instructions G) ⟨some (control G .beginShape),.inl none,
      afterShape G raw witness (SATProgramShapeVerifierTM.start raw witness)⟩ =
      some (StackPhaseLink.image (shapePhase G) (saved G raw witness) (SATProgramShapeVerifierTM.start raw witness)) := rfl
  have run := follow G lifted (one G h)
  have ticks (L : Nat) : copySlots.length*(2*(L+1))+1+1 = copyClock L-1 := by simp [copySlots,copyClock]; omega
  exact weaken G run (by rw [ticks]; omega)

private theorem other_shape (G : Generator) (raw witness : List Bool) (c : SATProgramShapeVerifierTM.Cfg)
    (k : Stack G) (outside : ¬∃ j, (shapePhase G).slot j = k) : afterShape G raw witness c k = saved G raw witness k :=
  StackPhaseLink.place_other (shapePhase G) _ _ _ outside

private theorem second_snapshot_start (G : Generator) (raw witness : List Bool) (c : SATProgramShapeVerifierTM.Cfg) :
    StackPhaseLink.image (copyPhase G true) (afterShape G raw witness c)
      (StackSnapshotTM.ready copySlots (0,false) (archive raw witness) (fun _ => []) (fun _ => [])) =
      ⟨some (.inl (true,(0,false))),.inl none,afterShape G raw witness c⟩ := by
  have eq := StackPhaseLink.place_agrees (copyPhase G true) (snapshot_inj G true) (afterShape G raw witness c)
    (afterShape G raw witness c) (StackSnapshotTM.ready copySlots (0,false) (archive raw witness) (fun _ => []) (fun _ => [])).stk
    (fun k => by
      cases k with
      | source b => cases b <;> exact other_shape G raw witness c _ (by rintro ⟨j,e⟩; cases e)
      | scratch b => exact other_shape G raw witness c _ (by rintro ⟨j,e⟩; cases e)
      | target b => cases b <;> exact other_shape G raw witness c _ (by rintro ⟨j,e⟩; cases e)) (fun _ _ => rfl)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private def signSeed (G : Generator) (raw witness : List Bool) (c : SATProgramShapeVerifierTM.Cfg) : Tapes G :=
  StackPhaseLink.place (signsPhase G) (withWitness G raw witness c) (initList (SATProgramRawSignsTM.machine G) raw).stk

private theorem second_snapshot_end (G : Generator) (raw witness : List Bool) (c : SATProgramShapeVerifierTM.Cfg) :
    StackPhaseLink.image (copyPhase G true) (afterShape G raw witness c)
      (StackSnapshotTM.config copySlots none (archive raw witness) (fun _ => []) (archive raw witness)) =
      ⟨some (control G .beginSigns),.inl none,signSeed G raw witness c⟩ := by
  have put (k : SATProgramRawSignsTM.Stack G) : signSeed G raw witness c (.inr (.inr (.inl k))) =
      (initList (SATProgramRawSignsTM.machine G) raw).stk k :=
    StackPhaseLink.place_here (signsPhase G) (signs_inj G) _ _ k
  have keep (k : Stack G) (miss : ¬∃ j, (signsPhase G).slot j = k) :
      signSeed G raw witness c k = withWitness G raw witness c k :=
    StackPhaseLink.place_other (signsPhase G) _ _ _ miss
  have eq := StackPhaseLink.place_agrees (copyPhase G true) (snapshot_inj G true) (afterShape G raw witness c)
    (signSeed G raw witness c) (StackSnapshotTM.config copySlots none (archive raw witness) (fun _ => []) (archive raw witness)).stk
    (fun k => by
      cases k with
      | source b =>
        have h : signSeed G raw witness c (.inl (.source b)) = afterShape G raw witness c (.inl (.source b)) :=
          keep (.inl (.source b)) (by rintro ⟨j,e⟩; cases e)
        have unchanged := other_shape G raw witness c (.inl (.source b)) (by rintro ⟨j,e⟩; cases e)
        cases b <;> exact h.trans unchanged
      | scratch b =>
        have eq := keep (.inl (.scratch b)) (by rintro ⟨j,e⟩; cases e)
        have unchanged := other_shape G raw witness c (.inl (.scratch b)) (by rintro ⟨j,e⟩; cases e)
        exact eq.trans unchanged
      | target b =>
        cases b with
        | false => exact (put (SATProgramRawSignsTM.input G)).trans (by rfl)
        | true => exact keep (.inr (.inr (.inr (.inr .witness)))) (by rintro ⟨j,e⟩; cases e))
    (fun k miss => by
      rcases k with (k|(k|(k|k)))
      · exact keep (.inl k) (by rintro ⟨j,e⟩; cases e)
      · exact keep (.inr (.inl k)) (by rintro ⟨j,e⟩; cases e)
      · rw [put]
        have off : k ≠ (SATProgramRawSignsTM.machine G).k₀ := fun e => miss ⟨.target false,by cases e; rfl⟩
        exact (dite_eq_right off).trans (other_shape G raw witness c (.inr (.inr (.inl k))) (by rintro ⟨j,e⟩; cases e)).symm
      · rcases k with (k|k)
        · exact keep (.inr (.inr (.inr (.inl k)))) (by rintro ⟨j,e⟩; cases e)
        · cases k with
          | witness => exact False.elim (miss ⟨.target true,rfl⟩)
          | _ => exact keep _ (by rintro ⟨j,e⟩; cases e))
  unfold StackPhaseLink.image
  rw [eq]
  rfl

/-- After a successful shape check, replay the original input through the
sign machine and supply the preserved witness to the later SAT row scan. -/
theorem prepare_signs (G : Generator) (raw witness : List Bool) (c : SATProgramShapeVerifierTM.Cfg)
    (halt : c.l = none) (passed : SATProgramShapeVerifierTM.accepted c.var = true) :
    Runs G (StackPhaseLink.image (shapePhase G) (saved G raw witness) c)
      (StackPhaseLink.image (signsPhase G) (withWitness G raw witness c) (initList (SATProgramRawSignsTM.machine G) raw))
      (copyClock (raw.length+witness.length)) := by
  have enter : TM2.step (instructions G) (StackPhaseLink.image (shapePhase G) (saved G raw witness) c) =
      some (StackPhaseLink.image (copyPhase G true) (afterShape G raw witness c)
        (StackSnapshotTM.ready copySlots (0,false) (archive raw witness) (fun _ => []) (fun _ => []))) := by
    rw [second_snapshot_start]
    unfold StackPhaseLink.image
    rw [halt]
    change some (TM2.stepAux (instructions G (control G .afterShape)) ((shapePhase G).save c.var) (afterShape G raw witness c)) = _
    simp [instructions,control,shapePhase,TM2.stepAux,Sum.elim,passed]
  have copied := StackSnapshotTM.run_snapshot (Γ := CopyAlphabet) copySlots (by decide) false true
    (archive raw witness) (fun _ => []) (raw.length+witness.length) (archive_size raw witness)
  rw [copied_target] at copied
  have lifted := StackPhaseLink.embed_run (copyPhase G true) (snapshot_inj G true) (fun _ => rfl) (afterShape G raw witness c)
    (StackSnapshotTM.instructions (Γ := CopyAlphabet) copySlots) (instructions G) (fun _ => rfl) copied
  rw [second_snapshot_end] at lifted
  have go : TM2.step (instructions G) ⟨some (control G .beginSigns),.inl none,signSeed G raw witness c⟩ =
      some (StackPhaseLink.image (signsPhase G) (withWitness G raw witness c) (initList (SATProgramRawSignsTM.machine G) raw)) := rfl
  have run := follow G (follow G (one G enter) lifted) (one G go)
  have time (N : Nat) : 1+(copySlots.length*(2*(N+1))+1)+1 = copyClock N := by simp [copySlots,copyClock]; omega
  exact time _ ▸ run

end

end NPOracle.SATProgramRankVerifierTM
