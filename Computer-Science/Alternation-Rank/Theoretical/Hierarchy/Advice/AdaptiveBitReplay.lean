import Theoretical.Hierarchy.Advice.PrefixFinder
import Theoretical.Machines.BitOracle.BitOracleReplayTM
import Theoretical.Hierarchy.Toda.TodaUniform

namespace NPOracle.AdaptiveBit

open Turing BitOracleTime BitOracleReplay BitEmit PrefixSearch SATQueryCertificate ThresholdEncoding
  TodaExistential.Timed

/-- The suffix machine prepends the complement of each answer. -/
def history (s : List Bool) := (s.map Bool.not).reverse

private def invert : BitStream.Table :=
  ⟨Unit,inferInstance,(),fun _ b => ((),some (!b)),fun _ => none⟩

private theorem history_writer {A : Type} {s v : A → List Bool} (h : Writes s v) :
    Writes s (fun a => history (v a)) := by
  have scan (w : List Bool) : invert.scan () w = w.map Bool.not := by
    induction w with
    | nil => rfl
    | cons b _ ih => exact congrArg (List.cons (!b)) ih
  exact (h.map (stream invert true)).eq (fun a => congrArg List.reverse (scan (v a)))

variable (M : Machine)

def state (w s : List Bool) := replay M w (history s)

private theorem write_result {A : Type} {src w s : A → List Bool}
    (hw : Writes src w) (hs : Writes src s) (mode : Bool) :
    Writes src (fun a => BitOracleReplayTM.result M mode (state M (w a) (s a))) := by
  have framed : Writes src (fun a => frame (w a) (history (s a))) :=
    (hw.length.unary.append hw).append (history_writer hs)
  exact (framed.map (g := (BitOracleReplayTM.generator M mode).generate) ⟨_,rfl⟩).eq
    (fun a => BitOracleReplayTM.generate M mode _ _)

/-- A time bound is needed only for the genuine run. The next question
and final decision are generated on every hypothetical reply history. -/
theorem writers :
    (∃ G : Generator, ∀ w k s,
      G.generate (PrefixSearch.Task.request w k s) = query M (state M w s)) ∧
    (∃ H : Generator, ∀ w s,
      H.generate (frame (frame w s) []) = [report M (state M w s)]) := by
  constructor
  · let T := List Bool × Nat × List Bool
    let src := fun a : T => PrefixSearch.Task.request a.1 a.2.1 a.2.2
    obtain ⟨hw,hs⟩ := read_frame (s := src) (w := Prod.fst)
      (r := fun a => unary a.2.1 ++ a.2.2) (Writes.input src)
    have tail : Writes src (fun a => a.2.2) :=
      (hs.map (stream BitStream.untag false)).eq fun a => drop_index _ _
    obtain ⟨G,hG⟩ := write_result M hw tail false
    exact ⟨G,fun w k s => hG (w,k,s)⟩
  · let src := fun a : List Bool × List Bool => frame (frame a.1 a.2) []
    have h := (read_frame (s := src) (w := fun a => frame a.1 a.2)
      (r := fun _ => []) (Writes.input src)).1
    obtain ⟨hw,hs⟩ := read_frame (w := Prod.fst) (r := Prod.snd) h
    obtain ⟨H,hH⟩ := write_result M hw hs true
    exact ⟨H,fun w s => hH (w,s)⟩

private theorem append (w s : List Bool) (b : Bool) :
    state M w ((!b)::s) = advance M (state M w s) b := by
  simp only [state,history,List.map_cons,Bool.not_not,List.reverse_cons,replay,
    List.foldl_append,List.foldl_cons,List.foldl_nil]

private theorem next (O : List Bool → Bool) (a d : M.base.Cfg) (h : M.step O a = some d) :
    advance M a (O (query M a)) = d := by
  obtain ⟨l,v,w⟩ := a
  cases l with
  | none => cases h
  | some l =>
    cases e : M.calls l <;>
      simp [Machine.step,advance,instruction,query,FinTM2.step,TM2.step,e] at h ⊢ <;>
      exact Option.some.inj h

theorem exact_trace (O F : List Bool → Bool) (w : List Bool)
    (hf : ∀ k s, F (PrefixSearch.Task.request w k s) = O (query M (state M w s)))
    {a d : M.base.Cfg} {n : Nat} {qs : List (List Bool)}
    (log : Trace (M.step O) M.queryAt a d n qs) (stop : d.l = none)
    (k : Nat) (s : List Bool) (le : n ≤ k) (entry : state M w s = a) :
    state M w ((PrefixSearch.Task.grow w k s).eval F) = d := by
  induction log generalizing k s with
  | refl a =>
    induction k generalizing s with
    | zero => exact entry
    | succ k ih =>
      exact ih _ (Nat.zero_le _) ((append M _ _ _).trans (by rw [entry]; simp [advance,stop]))
  | next step _ ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [PrefixSearch.Task.grow,OracleDecision.eval,hf]
      refine ih stop k _ (Nat.le_of_succ_le_succ le) ?_
      rw [append,entry]
      exact next M O _ _ step

end NPOracle.AdaptiveBit
