import Theoretical.Hierarchy.H2.H2OracleBatch

namespace NPOracle.H2Closure.Layered

open Exposure Polynomial BitOracleTime BitEmit RawSATBatch SATQueryCertificate
  ThresholdEncoding
open BitQuerySubstitution (Returns)

noncomputable section

private def size (p : Programs) : Polynomial Nat :=
  2 * X + 1 + p.2.1 + p.2.2 * C (growth p.1)

private def code (e : Programs → Nat) (z : Programs × Word) :=
  true :: frame (unary (e z.1)) (frame z.2 (unary ((size z.1).eval z.2.length)))

private theorem injective {e : Programs → Nat} (h : Function.Injective e) :
    Function.Injective (code e) := by
  rintro ⟨p,x⟩ ⟨q,y⟩ eq
  obtain ⟨u,v⟩ := SemanticGraph.frame_eq_iff (List.cons.inj eq).2
  have same := congrArg List.length u
  simp only [unary_length, Nat.add_left_inj] at same
  exact Prod.ext (h same) (SemanticGraph.frame_eq_iff v).1

private def evaluated (z : Programs × Word) (g : Answers) :=
  let p := z.1
  let w := z.2
  let y := fun a : Transcript (p.2.1.eval w.length) =>
    compute p.1 g (beforeInput w a) (p.2.2.eval w.length) = [true]
  (eventCount _ y).testBit 0

private theorem bounded (p : Programs) (w : Word) (g : Answers)
    (a : Transcript (p.2.1.eval w.length)) (u : Word)
    (h : u ∈ calls p.1 g (beforeInput w a) (p.2.2.eval w.length)) :
    u.length ≤ (size p).eval w.length := by
  have le := length _ _ _ _ _ h
  simpa only [size, eval_add, eval_mul, eval_ofNat, eval_X, eval_C, eval_one, before_input_length] using le

private theorem computed_count {F : Rule} {D : Data} {f : Word → Nat}
    (h : InSharpPRel (graph F D) f) :
    ∃ p : Programs, ∀ w, evaluated (p,w) (oracle F D) = (f w).testBit 0 := by
  obtain ⟨M,P,T,ok⟩ := h
  refine ⟨(model M,P,T), fun w => ?_⟩
  obtain ⟨total, count⟩ := ok w
  have eq (a : Transcript (P.eval w.length)) :
      compute (model M) (oracle F D) (beforeInput w a) (T.eval w.length) = [true] ↔
      Returns M (characteristic (graph F D)) (beforeInput w a) [true] (T.eval w.length) := by
    rw [← char_graph]
    refine ⟨fun yes => ?_, faithful⟩
    obtain ⟨b, ran⟩ := total a
    exact ((faithful ran).symm.trans yes) ▸ ran
  unfold evaluated
  rw [count]
  exact congrArg (fun y : Transcript (P.eval w.length) → Prop => (eventCount _ y).testBit 0)
    (funext fun a => propext (eq a))

/-- The stored answer at a coded address depends only on shorter layers.
The polynomial padding is computed from the actual replay growth bound. -/
theorem rule : ∃ F : Rule, ∀ D : Data, ∀ f, InSharpPRel (graph F D) f →
    ∃ q : Word → Word, Writes id q ∧
      ∀ w, value F D (q w) = (f w).testBit 0 := by
  let _ := programs_countable
  obtain ⟨e, he⟩ := Countable.exists_injective_nat Programs
  let F := Function.extend (code e) evaluated (fun _ _ => false)
  refine ⟨F, fun D f h => ?_⟩
  obtain ⟨p, good⟩ := computed_count h
  let q := fun w => code e (p,w)
  refine ⟨q, ?_, fun w => ?_⟩
  · have hw := Writes.input (id : Word → Word)
    exact (Writes.fixed _ [true]).append ((Writes.fixed _ (unary (e p))).pair
      (hw.pair (hw.length.eval (size p)).unary))
  have hw : (size p).eval w.length < (q w).length := by
    simp only [q, code, frame, List.length_cons, List.length_append, unary_length]
    omega
  have eq : F (q w) = evaluated (p,w) :=
    (injective he).extend_apply _ _ (p,w)
  have step (a : Transcript (p.2.1.eval w.length)) :
      compute p.1 (oracle F D) (beforeInput w a) (p.2.2.eval w.length) =
        compute p.1 (cut F D (q w).length) (beforeInput w a) (p.2.2.eval w.length) := by
    refine (stable _ _ _ _ _ ?_).2
    intro u hu
    have le := (bounded p w _ a u hu).trans_lt hw
    rw [cut_eq]
    split
    · rfl
    next bad => exact Bool.eq_false_iff.mpr fun yes => bad ((short F D yes).trans_lt le)
  change F (q w) (cut F D (q w).length) = _
  rw [eq, ← good]
  simp only [evaluated, step]

/-- There is one accepting path for the correct bit and none for the
other bit. This records both sides in the existing relative #P model. -/
def uniqueBits (O : Word → Prop) (d : Answers) :=
  ∀ b : Bool, InSharpPRel O (fun w => (characteristic (fun x => d x = b) w).toNat)

def oneParity (O : Word → Prop) (d : Answers) :=
  ∀ f, InSharpPRel O f → ∃ A : PolynomialSATBatchDecision,
    A.coins = 0 ∧ (∀ w a, (A.batch w a).length = 1) ∧
    ∀ w a, A.output d w a = (f w).testBit 0

/-- Validity can be tested using the two queries for b = 0 and b = 1. -/
def accepts (O : Word → Prop) (x v : Word) := ∃ b, O (pack (false :: x) b v)

def succeeds (O : Word → Prop) (M : Machine) (P T : Polynomial Nat)
    {n : Nat} (a : Transcript (P.eval n)) (x : Transcript n) :=
  ∃ v, accepts O (List.ofFn x) v ∧
    Returns M (characteristic O) (raw P a x) v (T.eval n)

theorem accepts_iff (F : Rule) (D : Data) (x v : Word) :
    accepts (graph F D) x v ↔ v = List.ofFn (key D (false :: x)) := by
  simp only [accepts, graph, read, exists_eq_left]

/-- This is a relativized obstruction. The verifier uses the constructed
oracle. No separation for ordinary circuit SAT is asserted. Even exact
one-question parity for every relative counting verifier is compatible
with sparse recovery on a total, unique-certificate search problem. -/
theorem separation :
    ∃ (O : Word → Prop) (d : Answers),
      uniqueBits O d ∧ oneParity O d ∧
      uniqueBits O (fun x => d (false :: x)) ∧
      (∀ x, ∃! v, accepts O x v) ∧
      (∀ x v, accepts O x v → v.length = 3*(x.length+1) ∧ O (pack (false :: x) (d (false :: x)) v)) ∧
      ∀ (M : Machine) (P T Q : Polynomial Nat) (floor : Nat), ∃ n ≥ floor,
        ∀ a : Transcript (P.eval n),
          (∃ x : Transcript n, ¬ Returns M (characteristic O) (raw P a x)
            [d (false :: List.ofFn x)] (T.eval n)) ∧
          eventCount _ (succeeds O M P T (n := n) a) ≤ P.eval n ∧
          Q.eval n * eventCount _ (succeeds O M P T (n := n) a) < 2^n := by
  obtain ⟨F, universal⟩ := rule
  obtain ⟨D, fail⟩ := machines F
  refine ⟨graph F D, value F D, table_count F D, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨q, write, eq⟩ := universal D f hf
    obtain ⟨A, coins, batch, post⟩ := one_query q write
    exact ⟨A, coins, fun w a => by rw [batch]; rfl, fun w a => (post _ w a).trans (eq w)⟩
  · exact table_count_map F D (fun x => false :: x) ((Writes.fixed _ [false]).append (Writes.input id))
      (X+1) (fun x => by simp)
  · intro x
    exact ⟨_, (accepts_iff F D _ _).mpr rfl, fun v => (accepts_iff F D x v).mp⟩
  · intro x v h
    rw [(accepts_iff F D x v).mp h]
    exact ⟨by simp [mul_add], (read _ _ _ _ _).mpr ⟨rfl,rfl⟩⟩
  intro M P T Q floor
  obtain ⟨n, ge, at_n⟩ := fail (model M) P T Q floor
  refine ⟨n,ge,fun a => ?_⟩
  obtain ⟨⟨x, bad⟩, small, rate⟩ := at_n a
  have le : eventCount _ (succeeds (graph F D) M P T (n := n) a) ≤
      eventCount _ (solved (model M) P T F D n a) := by
    apply eventCount_mono
    rintro y ⟨v, ok, ran⟩
    have eq := faithful ran
    rw [char_graph] at eq
    exact eq.trans ((accepts_iff F D _ _).mp ok)
  refine ⟨⟨x, fun ran => bad ?_⟩, le.trans small, (Nat.mul_le_mul_left _ le).trans_lt rate⟩
  have eq := faithful ran
  rw [char_graph] at eq
  rw [eq]
  rfl

end
end NPOracle.H2Closure.Layered
