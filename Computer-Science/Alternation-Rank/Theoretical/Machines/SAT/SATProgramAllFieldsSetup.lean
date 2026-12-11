import Theoretical.Machines.SAT.SATProgramAllFieldsTMModel
import Theoretical.Machines.Core.ProgramSignRowTM
import Theoretical.Machines.Core.StackSnapshotTM

namespace NPOracle.SATProgramAllFieldsTM

open Turing StateTransition SATQueryCertificate

noncomputable section

set_option maxRecDepth 4096

abbrev Runs (G : Generator) (a b : Cfg G) (n : Nat) :=
  Nonempty (EvalsToInTime (TM2.step (instructions G)) a (some b) n)

theorem one (G : Generator) {a b : Cfg G} (h : TM2.step (instructions G) a = some b) : Runs G a b 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩

theorem follow (G : Generator) {a b c : Cfg G} {m n : Nat} (h : Runs G a b m) (g : Runs G b c n) :
    Runs G a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (TM2.step (instructions G)) m n a b (some c) h g⟩

theorem weaken (G : Generator) {a b : Cfg G} {m n : Nat} (h : Runs G a b m) (le : m ≤ n) : Runs G a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

private theorem row_injective (G : Generator) : Function.Injective (rowPhase G).slot := by
  intro k j h
  change rowSlot G k = rowSlot G j at h
  cases k <;> cases j <;> first
  | cases h; rfl
  | rename_i a b; cases a <;> cases b <;> cases h <;> rfl
  | rename_i b; cases b <;> cases h

private theorem copy_injective (G : Generator) : Function.Injective (copyPhase G).slot := by
  intro k j h
  cases k <;> cases j <;> rename_i a b <;> cases a <;> cases b <;> cases h <;> rfl

theorem field_injective (G : Generator) : Function.Injective (fieldPhase G).slot := by
  intro k j h
  cases h
  rfl

private def prepared (G : Generator) (raw pos neg : List Bool) (i remaining : Nat) (p n data : List Bool) : Bank G
  | .inl k => bank G raw pos neg i remaining (.inl k)
  | .inr k => (SATProgramFieldMonotoneTM.start G data i p n).stk k

private def assembled (G : Generator) (raw pos neg : List Bool) (i remaining : Nat) (p n : List Bool) : Cfg G :=
  ⟨some (control G .afterRow),.inl {okay := true},prepared G raw pos neg i remaining p n []⟩

private theorem row_start (G : Generator) (raw pos neg : List Bool) (i remaining : Nat) :
    StackPhaseLink.image (rowPhase G) (bank G raw pos neg i remaining) (ProgramSignRowTM.start i remaining pos neg) =
      ⟨some (.inl (.scan true)),.inl {},bank G raw pos neg i remaining⟩ := by
  have h := StackPhaseLink.place_agrees (rowPhase G) (row_injective G) (bank G raw pos neg i remaining)
    (bank G raw pos neg i remaining) (ProgramSignRowTM.start i remaining pos neg).stk
    (fun k => by cases k <;> first | rfl | rename_i b; cases b <;> rfl) (fun _ _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem row_done (G : Generator) (raw pos neg restP restN : List Bool) (i remaining : Nat) (p n : List Bool) :
    StackPhaseLink.image (rowPhase G) (bank G raw pos neg i remaining)
      (ProgramSignRowTM.final i remaining restP restN p n) = assembled G raw restP restN i remaining p n := by
  have land := StackPhaseLink.place_agrees (rowPhase G) (row_injective G) (bank G raw pos neg i remaining)
    (prepared G raw restP restN i remaining p n []) (ProgramSignRowTM.final i remaining restP restN p n).stk
    (fun k => by cases k <;> first | rfl | rename_i b; cases b <;> rfl)
    (fun k outside => by
      rcases k with ((k|b)|((k|k)|u))
      · cases k with
        | plane b => exact False.elim (outside ⟨.plane b,rfl⟩)
        | counter b => exact False.elim (outside ⟨.counter b,rfl⟩)
        | _ => rfl
      · cases b <;> rfl
      · obtain ⟨side,lane⟩ := k
        cases side with
        | true => rfl
        | false =>
          cases lane with
          | left => exact False.elim (outside ⟨.history false,rfl⟩)
          | right => exact False.elim (outside ⟨.history true,rfl⟩)
          | positive => exact False.elim (outside ⟨.row false,rfl⟩)
          | negative => exact False.elim (outside ⟨.row true,rfl⟩)
      · rcases k with (k|k)
        · cases k with
          | source j =>
            cases j with
            | index => exact False.elim (outside ⟨.index,rfl⟩)
            | _ => rfl
          | _ => rfl
        · rfl
      · rfl)
  unfold StackPhaseLink.image
  rw [land]
  rfl

private def shot (raw : List Bool) : StackSnapshotTM.Bank CopyAlphabet := fun _ => raw

private theorem snapshot_start (G : Generator) (raw pos neg : List Bool) (i remaining : Nat) (p n : List Bool) :
    StackPhaseLink.image (copyPhase G) (prepared G raw pos neg i remaining p n [])
      (StackSnapshotTM.ready copySlots (0,false) (shot raw) (fun _ => []) (fun _ => [])) =
      ⟨some (.inr (.inl (0,false))),.inr (.inl none),prepared G raw pos neg i remaining p n []⟩ := by
  have h := StackPhaseLink.place_agrees (copyPhase G) (copy_injective G) (prepared G raw pos neg i remaining p n [])
    (prepared G raw pos neg i remaining p n []) (StackSnapshotTM.ready copySlots (0,false) (shot raw)
      (fun _ => []) (fun _ => [])).stk (fun k => by cases k <;> rfl) (fun _ _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem snapshot_done (G : Generator) (raw pos neg : List Bool) (i remaining : Nat) (p n : List Bool) :
    StackPhaseLink.image (copyPhase G) (prepared G raw pos neg i remaining p n [])
      (StackSnapshotTM.config copySlots none (shot raw) (fun _ => []) (shot raw)) =
      ⟨some (control G .afterCopy),.inr (.inl none),prepared G raw pos neg i remaining p n raw⟩ := by
  have h := StackPhaseLink.place_agrees (copyPhase G) (copy_injective G) (prepared G raw pos neg i remaining p n [])
    (prepared G raw pos neg i remaining p n raw) (StackSnapshotTM.config copySlots none (shot raw)
      (fun _ => []) (shot raw)).stk (fun k => by cases k <;> rfl) (fun k outside => by
      rcases k with (k|((k|k)|u))
      · rfl
      · obtain ⟨b,lane⟩ := k
        cases b <;> cases lane <;> rfl
      · rcases k with (k|k)
        · cases k with
          | source j =>
            cases j with
            | source => exact False.elim (outside ⟨.target (),rfl⟩)
            | _ => rfl
          | _ => rfl
        · rfl
      · rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem field_start_tapes (G : Generator) (raw pos neg : List Bool) (i remaining : Nat) (p n : List Bool) :
    StackPhaseLink.place (fieldPhase G) (bank G raw pos neg i remaining)
      (SATProgramFieldMonotoneTM.start G raw i p n).stk = prepared G raw pos neg i remaining p n raw := by
  refine StackPhaseLink.place_agrees (fieldPhase G) (field_injective G) _ _ _ (fun _ => rfl) (fun k outside => ?_)
  cases k with
  | inl k => rfl
  | inr k => exact False.elim (outside ⟨k,rfl⟩)

private theorem copy_field (G : Generator) (raw pos neg : List Bool) (i remaining L : Nat) (p n : List Bool)
    (fits : raw.length ≤ L) :
    Runs G (assembled G raw pos neg i remaining p n) (StackPhaseLink.image (fieldPhase G)
      (bank G raw pos neg i remaining) (SATProgramFieldMonotoneTM.start G raw i p n)) (2*L+5) := by
  have startCopy : TM2.step (instructions G) (assembled G raw pos neg i remaining p n) = some
      (StackPhaseLink.image (copyPhase G) (prepared G raw pos neg i remaining p n [])
        (StackSnapshotTM.ready copySlots (0,false) (shot raw) (fun _ => []) (fun _ => []))) := by
    rw [snapshot_start]
    rfl
  have copied := StackSnapshotTM.run_snapshot (Γ := CopyAlphabet) copySlots (by decide) () ()
    (shot raw) (fun _ => []) L (fun _ => fits)
  have target : StackSnapshotTM.targets copySlots (shot raw) (fun _ => []) = shot raw := by
    funext k
    cases k
    simp [StackSnapshotTM.targets,copySlots]
  rw [target] at copied
  have lifted := StackPhaseLink.embed_run (copyPhase G) (copy_injective G) (fun _ => rfl)
    (prepared G raw pos neg i remaining p n []) (StackSnapshotTM.instructions (Γ := CopyAlphabet) copySlots)
    (instructions G) (fun _ => rfl) copied
  rw [snapshot_done] at lifted
  have launch : TM2.step (instructions G)
      ⟨some (control G .afterCopy),.inr (.inl none),prepared G raw pos neg i remaining p n raw⟩ =
      some (StackPhaseLink.image (fieldPhase G) (bank G raw pos neg i remaining) (SATProgramFieldMonotoneTM.start G raw i p n)) := by
    unfold StackPhaseLink.image
    rw [field_start_tapes]
    rfl
  have run := follow G (follow G (one G startCopy) lifted) (one G launch)
  have time : 1+(copySlots.length*(2*(L+1))+1)+1 = 2*L+5 := by simp [copySlots]; omega
  exact time ▸ run

/-- One pass through the two raw sign rows and one physical snapshot of
the program field stream prepare the next single-field invocation. -/
theorem prepare_field (G : Generator) {n : Nat} (S : CertificateVerifier.Signs n) (i : Fin n)
    (raw positive negative : List Bool) (L : Nat) (fits : raw.length ≤ L)
    (hp : positive.length = n*n) (hn : negative.length = n*n)
    (decoded : ThresholdEncoding.readSigns n (positive++negative) = S) :
    let pos := List.ofFn (S.positive i)
    let neg := List.ofFn (S.negative i)
    let r := n-i.val
    Runs G (ready G raw (positive.drop (i.val*n)) (negative.drop (i.val*n)) i.val r)
      (StackPhaseLink.image (fieldPhase G)
        (bank G raw (positive.drop ((i.val+1)*n)) (negative.drop ((i.val+1)*n)) i.val r)
        (SATProgramFieldMonotoneTM.start G raw i.val pos neg)) (2*n+2*L+10) := by
  let pos := positive.drop (i.val*n)
  let neg := negative.drop (i.val*n)
  let tailP := positive.drop ((i.val+1)*n)
  let tailN := negative.drop ((i.val+1)*n)
  let r := n-i.val
  have nonzero : r = Nat.succ (r-1) := by dsimp [r]; have := i.isLt; omega
  have launch : TM2.step (instructions G) (ready G raw pos neg i.val r) =
      some (StackPhaseLink.image (rowPhase G) (bank G raw pos neg i.val r) (ProgramSignRowTM.start i.val r pos neg)) := by
    rw [row_start,nonzero]
    rfl
  have tape := ProgramSignRowTM.run_signed_row i S positive negative hp hn decoded
  have row := StackPhaseLink.embed_run (rowPhase G) (row_injective G) (fun _ => rfl) (bank G raw pos neg i.val r)
    ProgramSignRowTM.instructions (instructions G) (fun _ => rfl) tape
  change Runs G (StackPhaseLink.image (rowPhase G) (bank G raw pos neg i.val r) (ProgramSignRowTM.start i.val r pos neg))
    (StackPhaseLink.image (rowPhase G) (bank G raw pos neg i.val r)
      (ProgramSignRowTM.final i.val r tailP tailN (List.ofFn (S.positive i)) (List.ofFn (S.negative i)))) _ at row
  rw [row_done] at row
  have copied := copy_field G raw tailP tailN i.val r L (List.ofFn (S.positive i)) (List.ofFn (S.negative i)) fits
  have h := follow G (follow G (one G launch) row) copied
  have time : 1+(2*n+4)+(2*L+5) = 2*n+2*L+10 := by omega
  exact time ▸ h

end

end NPOracle.SATProgramAllFieldsTM
