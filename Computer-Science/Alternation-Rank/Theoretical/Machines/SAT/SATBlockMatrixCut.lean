import Theoretical.Machines.SAT.SATBlockMatrixBank

namespace NPOracle.SATBlockMatrixTM

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks

noncomputable section

abbrev RunsIn (G R : Generator) (a b : Cfg G R) (n : Nat) : Prop :=
  Nonempty (EvalsToInTime (machine G R).step a (some b) n)

theorem one (G R : Generator) {a b : Cfg G R} (h : (machine G R).step a = some b) :
    RunsIn G R a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

theorem follow (G R : Generator) {a b c : Cfg G R} {m n : Nat} (h : RunsIn G R a b m) (g : RunsIn G R b c n) :
    RunsIn G R a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine G R).step m n a b (some c) first next⟩

def move (x : Fields) (p : Cut) (row suffix : List Bool) : Fields :=
  Function.update (Function.update x (source p) suffix) (target p) row

def done (G R : Generator) (s : Layout) (word first : List Bool) (p : Cut) (x : Fields) (n : Widths) : Cfg G R :=
  ⟨some (.inr (.inr (some p))),.inl {found := true},bank G R s word first x n⟩

variable (G R : Generator) (s : Layout) (word first : List Bool) (p : Cut) (x : Fields) (n : Widths)

private theorem read_inj : Function.Injective (readPhase G R p).slot := by
  intro a b e
  cases a <;> cases b <;> first | rfl | cases p <;> cases e

private theorem src :
    bank G R s word first x n ((readPhase G R p).slot .source) =
      StackPhaseLink.encodeTape (readPhase G R p) .source (x (source p)) := by
  cases p <;> exact at_port G R s word first x _

private theorem dst :
    bank G R s word first x n ((readPhase G R p).slot .output) =
      StackPhaseLink.encodeTape (readPhase G R p) .output (x (target p)) := by
  cases p <;> exact at_port G R s word first x _

private theorem keep (row suffix : List Bool) (k : Stack G R)
    (no : ¬ ∃ j, (readPhase G R p).slot j = k) :
    bank G R s word first (move x p row suffix) (Function.update n p 0) k = bank G R s word first x n k := by
  rcases k with (k | ⟨q,k⟩)
  · by_cases hit : ∃ f, port G R f = k
    · obtain ⟨f,rfl⟩ := hit
      have a : f ≠ source p := by rintro rfl; exact no ⟨.source,rfl⟩
      have b : f ≠ target p := by rintro rfl; exact no ⟨.output,rfl⟩
      change (table G R s word first (move x p row suffix)).stk (port G R f) =
        (table G R s word first x).stk (port G R f)
      rw [at_port, at_port, move, Function.update_of_ne b, Function.update_of_ne a]
    · exact off_ports G R s word first _ _ k hit
  · cases k with
    | width =>
      have neq : q ≠ p := by rintro rfl; exact no ⟨.width,rfl⟩
      simp only [bank, Function.update_of_ne neq]
    | _ => rfl

theorem run_cut (row suffix : List Bool) (input : x (source p) = row ++ suffix)
    (empty : x (target p) = []) (size : row.length = n p) :
    RunsIn G R (ready G R s word first p x n)
      (done G R s word first p (move x p row suffix) (Function.update n p 0)) (2 * n p + 3) := by
  let a := FixedBlockSelectTM.start (row ++ suffix) (n p) 0
  let b := FixedBlockSelectTM.finish row suffix
  let t := bank G R s word first x n
  let y := move x p row suffix
  let m := Function.update n p 0
  have startEq : StackPhaseLink.place (readPhase G R p) t a.stk = t := by
    apply StackPhaseLink.place_agrees _ (read_inj G R p)
    · intro k
      cases k with
      | source => exact (src G R s word first p x n).trans (congrArg _ input)
      | output => exact (dst G R s word first p x n).trans (congrArg _ empty)
      | _ => rfl
    · exact fun _ _ => rfl
  have endEq : StackPhaseLink.place (readPhase G R p) t b.stk = bank G R s word first y m := by
    have sourceEq : y (source p) = suffix := by cases p <;> rfl
    have targetEq : y (target p) = row := by cases p <;> rfl
    apply StackPhaseLink.place_agrees _ (read_inj G R p)
    · intro k
      cases k with
      | source => exact (src G R s word first p y m).trans (congrArg _ sourceEq)
      | output => exact (dst G R s word first p y m).trans (congrArg _ targetEq)
      | width =>
        change List.replicate (Function.update n p 0 p) () = []
        rw [Function.update_self]; rfl
      | _ => rfl
    · exact keep G R s word first p x n row suffix
  have step := FixedBlockSelectTM.run_select (n p) [] row suffix (by simp) size
  have run := StackPhaseLink.embed_run (readPhase G R p) (read_inj G R p) (fun _ => rfl) t
    FixedBlockSelectTM.instructions (instructions G R) (fun _ => rfl) step
  have initial : StackPhaseLink.image (readPhase G R p) t a = ready G R s word first p x n :=
    congrArg (fun u => (⟨some (.inl (p,.choose)),.inl {},u⟩ : Cfg G R)) startEq
  have last : StackPhaseLink.image (readPhase G R p) t b = done G R s word first p y m :=
    congrArg (fun u => (⟨some (.inr (.inr (some p))),.inl {found := true},u⟩ : Cfg G R)) endEq
  rw [← initial, ← last, ← Nat.one_mul (2 * n p + 3)]
  exact run

end

end NPOracle.SATBlockMatrixTM
