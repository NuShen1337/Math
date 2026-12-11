import Theoretical.Machines.SAT.SATProgramRawSignsTMModel
import Theoretical.Machines.SAT.SATProgramAllFieldsTM
import Theoretical.Machines.Core.StackSnapshotTM
import Mathlib.Tactic.Linarith

namespace NPOracle.SATProgramRawSignsTM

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

def blank (G : Generator) : Tapes G := fun _ => []

private theorem header_injective (G : Generator) (split : Bool) : Function.Injective (headerPhase G split).slot := by
  intro a b h
  cases split <;> cases a <;> cases b <;> cases h <;> rfl

private theorem copy_injective (G : Generator) : Function.Injective (copyPhase G).slot := by
  intro a b h
  cases a <;> cases b <;> rename_i u v <;> cases u <;> cases v <;> cases h <;> rfl

theorem fields_injective (G : Generator) : Function.Injective (fieldsPhase G).slot := by
  intro a b h
  cases h
  rfl

private theorem initial (G : Generator) (raw : List Bool) :
    StackPhaseLink.image (headerPhase G false) (blank G) (initList RankHeaderTM.machine raw) = initList (machine G) raw := by
  have eq := StackPhaseLink.place_agrees (headerPhase G false) (header_injective G false) (blank G)
    (initList (machine G) raw).stk (initList RankHeaderTM.machine raw).stk (fun k => by cases k <;> rfl)
    (fun k outside => by
      have ne : k ≠ (machine G).k₀ := fun h => outside ⟨.source,h.symm⟩
      exact dite_eq_right ne)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private theorem header_end (G : Generator) (h : RankHeaderTM.Header) :
    StackPhaseLink.image (headerPhase G false) (blank G) (RankHeaderTM.headerFinal h) =
      ⟨some (control G .afterHeader),.inl {accepted := true},bank G h.circuits [] h.signs h.queries 0⟩ := by
  have eq := StackPhaseLink.place_agrees (headerPhase G false) (header_injective G false) (blank G)
    (bank G h.circuits [] h.signs h.queries 0) (RankHeaderTM.headerFinal h).stk (fun k => by cases k <;> rfl)
    (fun k outside => by
      rcases k with (((k|b)|k)|k)
      · cases k with
        | plane b => cases b with
          | false => rfl
          | true => exact False.elim (outside ⟨.signs,rfl⟩)
        | counter b => cases b with
          | false => exact False.elim (outside ⟨.width,rfl⟩)
          | true => rfl
        | _ => rfl
      · cases b with
        | false => exact False.elim (outside ⟨.source,rfl⟩)
        | true => rfl
      · rfl
      · cases k <;> rfl)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private def widthWord (n : Nat) : StackSnapshotTM.Bank WidthAlphabet := fun _ => List.replicate n ()

private theorem copy_start (G : Generator) (h : RankHeaderTM.Header) :
    StackPhaseLink.image (copyPhase G) (bank G h.circuits [] h.signs h.queries 0)
      (StackSnapshotTM.ready copySlots (0,false) (widthWord h.queries) (fun _ => []) (fun _ => [])) =
      ⟨some (.inr (.inl (0,false))),.inr (.inl none),bank G h.circuits [] h.signs h.queries 0⟩ := by
  have eq := StackPhaseLink.place_agrees (copyPhase G) (copy_injective G) (bank G h.circuits [] h.signs h.queries 0)
    (bank G h.circuits [] h.signs h.queries 0)
    (StackSnapshotTM.ready copySlots (0,false) (widthWord h.queries) (fun _ => []) (fun _ => [])).stk
    (fun k => by cases k <;> rfl) (fun _ _ => rfl)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private theorem copy_end (G : Generator) (h : RankHeaderTM.Header) :
    StackPhaseLink.image (copyPhase G) (bank G h.circuits [] h.signs h.queries 0)
      (StackSnapshotTM.config copySlots none (widthWord h.queries) (fun _ => []) (widthWord h.queries)) =
      ⟨some (control G .split),.inr (.inl none),bank G h.circuits [] h.signs h.queries h.queries⟩ := by
  have eq := StackPhaseLink.place_agrees (copyPhase G) (copy_injective G) (bank G h.circuits [] h.signs h.queries 0)
    (bank G h.circuits [] h.signs h.queries h.queries)
    (StackSnapshotTM.config copySlots none (widthWord h.queries) (fun _ => []) (widthWord h.queries)).stk
    (fun k => by cases k <;> rfl) (fun k outside => by
      cases k with
      | inl k => rfl
      | inr k =>
        cases k with
        | positiveRows => exact False.elim (outside ⟨.target (),rfl⟩)
        | _ => rfl)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private theorem split_start (G : Generator) (raw signs : List Bool) (n : Nat) :
    StackPhaseLink.image (headerPhase G true) (bank G raw [] signs n n)
      (RankHeaderTM.ready (.row false) {source := signs, width := List.replicate n (), positiveRows := List.replicate n ()}) =
      ⟨some (.inl (true,.row false)),.inl {},bank G raw [] signs n n⟩ := by
  have eq := StackPhaseLink.place_agrees (headerPhase G true) (header_injective G true) (bank G raw [] signs n n)
    (bank G raw [] signs n n)
    (RankHeaderTM.ready (.row false) {source := signs, width := List.replicate n (), positiveRows := List.replicate n ()}).stk
    (fun k => by cases k <;> rfl) (fun _ _ => rfl)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private theorem split_end (G : Generator) (raw signs pos neg : List Bool) (n : Nat) :
    StackPhaseLink.image (headerPhase G true) (bank G raw [] signs n n) (RankHeaderTM.headerFinal ⟨n,pos,neg⟩) =
      ⟨some (control G .afterSplit),.inl {accepted := true},bank G raw pos neg n 0⟩ := by
  have eq := StackPhaseLink.place_agrees (headerPhase G true) (header_injective G true) (bank G raw [] signs n n)
    (bank G raw pos neg n 0) (RankHeaderTM.headerFinal ⟨n,pos,neg⟩).stk (fun k => by cases k <;> rfl)
    (fun k outside => by
      rcases k with (((k|b)|k)|k)
      · cases k with
        | plane b => cases b with
          | false => exact False.elim (outside ⟨.signs,rfl⟩)
          | true => exact False.elim (outside ⟨.source,rfl⟩)
        | _ => first | rfl | rename_i b; cases b <;> rfl
      · cases b <;> rfl
      · rfl
      · cases k with
        | positiveRows => exact False.elim (outside ⟨.positiveRows,rfl⟩)
        | _ => rfl)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private theorem fields_start (G : Generator) (raw pos neg : List Bool) (n : Nat) :
    StackPhaseLink.image (fieldsPhase G) (blank G) (SATProgramAllFieldsTM.start G raw pos neg n) =
      ⟨some ((fieldsPhase G).label (SATProgramAllFieldsTM.control G .next)),
        (fieldsPhase G).save (SATProgramAllFieldsTM.result G none),bank G raw pos neg n 0⟩ := by
  have eq := StackPhaseLink.place_agrees (fieldsPhase G) (fields_injective G) (blank G) (bank G raw pos neg n 0)
    (SATProgramAllFieldsTM.start G raw pos neg n).stk (fun _ => rfl) (fun k outside => by
      cases k with
      | inl k => exact False.elim (outside ⟨k,rfl⟩)
      | inr k => cases k <;> rfl)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private theorem setup_budget (n L : Nat) (le : n ≤ L) :
    RankHeaderTM.headerTime n+1+(copySlots.length*(2*(n+1))+1)+1+(n*(2*n+3)+n*n+3)+1 ≤ headerClock L := by
  unfold RankHeaderTM.headerTime headerClock
  simp only [copySlots,List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul]
  have sq : n*n ≤ L*L := Nat.mul_le_mul le le
  nlinarith

/-- Parse the original raw header on the input tape and physically split
its two row-major sign planes. Start the all-fields machine with both
planes, the unchanged program field stream, and the original unary width. -/
theorem run_setup (G : Generator) {raw : List Bool} {h : RankHeaderTM.Header}
    (headed : RankHeaderTM.readHeader raw = some h) (positive negative : List Bool)
    (len : positive.length = h.queries*h.queries) (joined : positive++negative = h.signs) :
    Runs G (initList (machine G) raw) (StackPhaseLink.image (fieldsPhase G) (blank G)
      (SATProgramAllFieldsTM.start G h.circuits positive negative h.queries)) (headerClock raw.length) := by
  obtain ⟨actual,size⟩ := RankHeaderTM.read_header_success headed
  have parsed := StackPhaseLink.embed_run (headerPhase G false) (header_injective G false) (fun _ => rfl) (blank G)
    RankHeaderTM.instructions (instructions G) (fun _ => rfl) actual
  rw [initial,header_end] at parsed
  have copyEnter : TM2.step (instructions G)
      ⟨some (control G .afterHeader),.inl {accepted := true},bank G h.circuits [] h.signs h.queries 0⟩ =
      some (StackPhaseLink.image (copyPhase G) (bank G h.circuits [] h.signs h.queries 0)
        (StackSnapshotTM.ready copySlots (0,false) (widthWord h.queries) (fun _ => []) (fun _ => []))) := by
    rw [copy_start]
    rfl
  have copy := StackSnapshotTM.run_snapshot (Γ := WidthAlphabet) copySlots (by decide) () () (widthWord h.queries)
    (fun _ => []) h.queries (fun _ => by simp [widthWord])
  have target : StackSnapshotTM.targets copySlots (widthWord h.queries) (fun _ => []) = widthWord h.queries := by
    funext k
    cases k
    simp [StackSnapshotTM.targets,copySlots]
  rw [target] at copy
  have lifted := StackPhaseLink.embed_run (copyPhase G) (copy_injective G) (fun _ => rfl)
    (bank G h.circuits [] h.signs h.queries 0) (StackSnapshotTM.instructions (Γ := WidthAlphabet) copySlots)
    (instructions G) (fun _ => rfl) copy
  rw [copy_end] at lifted
  have splitEnter : TM2.step (instructions G)
      ⟨some (control G .split),.inr (.inl none),bank G h.circuits [] h.signs h.queries h.queries⟩ =
      some (StackPhaseLink.image (headerPhase G true) (bank G h.circuits [] h.signs h.queries h.queries)
        (RankHeaderTM.ready (.row false) {
          source := h.signs
          width := List.replicate h.queries ()
          positiveRows := List.replicate h.queries ()})) := by
    rw [split_start]
    rfl
  have split := RankHeaderTM.read_first_square h.queries positive negative len
  rw [joined] at split
  have separated := StackPhaseLink.embed_run (headerPhase G true) (header_injective G true) (fun _ => rfl)
    (bank G h.circuits [] h.signs h.queries h.queries) RankHeaderTM.instructions (instructions G) (fun _ => rfl) split
  rw [split_end] at separated
  have launch : TM2.step (instructions G) ⟨some (control G .afterSplit),.inl {accepted := true},
      bank G h.circuits positive negative h.queries 0⟩ =
      some (StackPhaseLink.image (fieldsPhase G) (blank G) (SATProgramAllFieldsTM.start G h.circuits positive negative h.queries)) := by
    rw [fields_start]
    rfl
  have all := follow G (follow G (follow G (follow G (follow G parsed (one G copyEnter)) lifted) (one G splitEnter)) separated)
    (one G launch)
  exact weaken G all (setup_budget h.queries raw.length (by omega))

/-- Invalid or truncated raw sign headers halt with the rejection bit. -/
theorem run_bad_header (G : Generator) {word : List Bool} (invalid : RankHeaderTM.readHeader word = none) :
    ∃ c, Runs G (initList (machine G) word) c (7*(word.length+1)+1) ∧ c.l = none ∧ verdict c.var = some false := by
  obtain ⟨r,ran,stop,result⟩ := RankHeaderTM.read_header_reject invalid
  have halt : r.l = none := by
    obtain ⟨l,v,t⟩ := r
    cases l with
    | none => rfl
    | some l => cases stop
  have bad : r.var.accepted = false := by
    cases h : r.var.accepted with
    | false => rfl
    | true => simp [RankHeaderTM.result,h] at result
  have inRun := StackPhaseLink.embed_run (headerPhase G false) (header_injective G false) (fun _ => rfl) (blank G)
    RankHeaderTM.instructions (instructions G) (fun _ => rfl) ran
  rw [initial] at inRun
  let out : Cfg G := ⟨none,.inr (.inr (.inr (some false))),StackPhaseLink.place (headerPhase G false) (blank G) r.stk⟩
  have finish : TM2.step (instructions G) (StackPhaseLink.image (headerPhase G false) (blank G) r) = some out := by
    unfold StackPhaseLink.image
    rw [halt]
    change some (TM2.stepAux (instructions G (control G .afterHeader)) (.inl r.var)
      (StackPhaseLink.place (headerPhase G false) (blank G) r.stk)) = some out
    simp [TM2.stepAux,headerPhase,control,instructions,bad,SATProgramRawSignsTM.finish,out,Sum.elim]
  exact ⟨out,follow G inRun (one G finish),rfl,rfl⟩

end

end NPOracle.SATProgramRawSignsTM
