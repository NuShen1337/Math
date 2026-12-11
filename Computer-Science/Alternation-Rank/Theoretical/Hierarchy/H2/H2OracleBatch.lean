import Theoretical.Hierarchy.H2.H2OracleMachines

namespace NPOracle.H2Closure.Layered

open Exposure Polynomial BitOracleTime BitEmit RawSATBatch H2Lowness SATQueryCertificate
  TodaExistential.Timed
open BitQuerySubstitution (Returns TracedReturns)

noncomputable section

private theorem single {X : Type} {s q : X → Word} (w : Writes s q) :
    ∃ (M : Machine) (t : Polynomial Nat), ∀ (g : Answers) (x : X),
      TracedReturns M g (s x) [g (q x)] (t.eval (s x).length) [q x] := by
  obtain ⟨G, gen⟩ := writes_frameWords (Counts.constant s 1) (fun x _ => q x)
    (w.row (fun _ => 1))
  let src := fun a : X × Bool => s a.1 ++ [a.2]
  have cut : Counts src (fun a => (s a.1).length) :=
    ((Writes.input src).length.sub (Counts.constant _ 1)).same fun a => by simp [src]
  obtain ⟨H, post⟩ := ((Writes.input src).drop cut).eq
    (g := fun a => [a.2]) (fun _ => List.drop_left)
  obtain ⟨M, t, run⟩ := nonadaptive_machine G H
  refine ⟨M,t,fun g x => ?_⟩
  have ok := run g (s x) [q x] (by simpa [List.ofFn_succ] using gen x)
  rw [List.map_cons, List.map_nil, show H.generate (s x ++ [g (q x)]) = [g (q x)]
    from post (x,g (q x))] at ok
  exact ok

/-- One deterministic nonadaptive question, compiled to the same
clocked batch model used by the unrelativized hypothesis. -/
theorem one_query (q : Word → Word) (write : Writes id q) :
    ∃ A : PolynomialSATBatchDecision, A.coins = 0 ∧
      (∀ w a, A.batch w a = [q w]) ∧ ∀ g w a, A.output g w a = g (q w) := by
  let X := Σ w : Word, Transcript ((0 : Polynomial Nat).eval w.length)
  let src := fun x : X => beforeInput x.1 x.2
  obtain ⟨hw,_⟩ := read_frame (w := Sigma.fst) (r := fun x : X => List.ofFn x.2) (Writes.input src)
  obtain ⟨M,t,h⟩ := single (write.pull (fun x : X => x.1) hw)
  let A : PolynomialSATBatchDecision :=
    { machine := M
      coins := 0
      time := t.comp (2 * Polynomial.X + 1)
      batch := fun w _ => [q w]
      output := fun g w _ => g (q w)
      runs := fun g w a => by
        have len : (src ⟨w,a⟩).length = (2 * Polynomial.X + 1 : Polynomial Nat).eval w.length := by
          simp [src, before_input_length]
        rw [eval_comp, ← len]
        exact h g ⟨w,a⟩ }
  exact ⟨A,rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩

variable (F : Rule) (D : Data)

def graph (w : Word) := oracle F D w = true

theorem char_graph : characteristic (graph F D) = oracle F D := by
  funext w
  exact Bool.eq_iff_iff.mpr (@decide_eq_true_iff _ (Classical.propDecidable _))

def table (b : Bool) (x : Word) := value F D x = b

theorem table_count_map (q : Word → Word) (write : Writes id q)
    (r : Polynomial Nat) (size : ∀ x, (q x).length = r.eval x.length) (b : Bool) :
    InSharpPRel (graph F D) (fun x => (characteristic (table F D b) (q x)).toNat) := by
  let p : Polynomial Nat := 3 * r
  let Dom := Σ x : Word, Transcript (p.eval x.length)
  let src := fun z : Dom => beforeInput z.1 z.2
  obtain ⟨hx,hv⟩ := read_frame (w := Sigma.fst) (r := fun z : Dom => List.ofFn z.2) (Writes.input src)
  have wr : Writes src (fun z => pack (q z.1) b (List.ofFn z.2)) :=
    (write.pull (fun z : Dom => z.1) hx).pair ((Writes.fixed _ [b]).append hv)
  obtain ⟨M,t,hr⟩ := single wr
  refine ⟨M,p,t.comp (2*X+1+p),fun x => ?_⟩
  let out (v : Transcript (p.eval x.length)) := oracle F D (pack (q x) b (List.ofFn v))
  have ran (v : Transcript (p.eval x.length)) :
      Returns M (characteristic (graph F D)) (beforeInput x v) [out v]
        ((t.comp (2*X+1+p)).eval x.length) := by
    have len : (src ⟨x,v⟩).length = (2*X+1+p).eval x.length := by simp [src, before_input_length]
    rw [eval_comp, ← len, char_graph]
    obtain ⟨c, run, stop, endp⟩ := hr (oracle F D) ⟨x,v⟩
    exact ⟨c,run.to_run,stop,endp⟩
  refine ⟨fun v => ⟨_, ran v⟩, ?_⟩
  have pred : (fun v : Transcript (p.eval x.length) =>
      Returns M (characteristic (graph F D)) (beforeInput x v) [true] ((t.comp (2*X+1+p)).eval x.length)) =
      fun v => b = value F D (q x) ∧ List.ofFn v = List.ofFn (key D (q x)) := by
    funext v
    apply propext
    rw [← read]
    constructor
    · intro h
      exact List.cons.inj ((faithful (ran v)).symm.trans (faithful h)) |>.1
    · intro h
      change out v = true at h
      exact h ▸ ran v
  rw [pred]
  have len : p.eval x.length = 3*(q x).length := by simp [p, size]
  rw [len]
  by_cases eq : value F D (q x) = b
  · have yes : characteristic (table F D b) (q x) = true := by
      exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr eq
    simp [yes, eq, eventCount]
    refine Eq.trans (Finset.card_singleton (key D (q x))).symm (congrArg Finset.card ?_)
    ext u
    simp
  have no : characteristic (table F D b) (q x) = false :=
    Bool.eq_false_iff.mpr fun h => eq ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp h)
  simp [no, Ne.symm eq, eventCount]

theorem table_count (b : Bool) :
    InSharpPRel (graph F D) (fun x => (characteristic (table F D b) x).toNat) :=
  table_count_map F D id (Writes.input id) X (fun x => by simp) b

theorem char_table (x : Word) :
    characteristic (table F D true) x = value F D x :=
  Bool.eq_iff_iff.mpr (@decide_eq_true_iff _ (Classical.propDecidable _))

end
end NPOracle.H2Closure.Layered
