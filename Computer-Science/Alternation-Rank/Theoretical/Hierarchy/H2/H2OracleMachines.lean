import Theoretical.Hierarchy.H2.H2OracleReplay
import Theoretical.LocalCert.LocalCertProtocol

namespace NPOracle.H2Closure.Layered

open Exposure FiniteReplay BitOracleTime SATQueryCertificate ThresholdEncoding
  RawSATBatch Polynomial Finset
open BitQuerySubstitution (Returns)

noncomputable section

abbrev Model := ↥(Set.range behaviour)

def model (M : Machine) : Model := ⟨behaviour M, M, rfl⟩

def growth (C : Model) := BitOracleRepeat.growth C.property.choose

theorem model_countable : Countable Model := FiniteReplay.countable.to_subtype

variable (C : Model) (g : Answers) (w : Word) (t : Nat)

private def sys : System t := fun _ past => g (C.val w (List.ofFn past)).1 = true

def calls : Finset Word := univ.image fun i : Fin t =>
  (C.val w (List.ofFn (history (NPOracle.run (sys C g w t)) i))).1

def compute : Word := (C.val w (List.ofFn (NPOracle.run (sys C g w t)))).2

theorem faithful {M : Machine} {O : Word → Prop} {w u : Word} {t : Nat}
    (ran : Returns M (characteristic O) w u t) :
    compute (model M) (characteristic O) w t = u := by
  have eq : sys (model M) (characteristic O) w t = BitOracleReplay.system M O w t := by
    funext i past
    exact propext (@decide_eq_true_iff _ (Classical.propDecidable _))
  obtain ⟨c, steps, stop, out⟩ := ran
  unfold compute
  rw [eq]
  change ((BitOracleReplay.replay M w _).stk M.base.k₁).map M.outputAlphabet = u
  rw [BitOracleReplay.replay_run M O w t c steps stop]
  exact out

theorem stable (f : Answers) (h : ∀ q ∈ calls C g w t, g q = f q) :
    calls C g w t = calls C f w t ∧ compute C g w t = compute C f w t := by
  have same : NPOracle.run (sys C g w t) = NPOracle.run (sys C f w t) := by
    refine runs_unique (F := sys C f w t) ?_ (run_spec _)
    intro i
    rw [run_spec (sys C g w t) i]
    exact iff_of_eq (congrArg (fun z => z = true) (h _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩)))
  simp only [calls, compute, same, and_self]

theorem length (v : Word) (mem : v ∈ calls C g w t) :
    v.length ≤ w.length + t * growth C := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp mem
  have le (b : Word) : (C.val w b).1.length ≤ w.length + b.length * growth C := by
    rw [← C.property.choose_spec]
    exact LocalCert.replay_query_length_le _ _ _
  refine (le _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
  rw [List.length_ofFn]
  exact i.isLt.le

variable (P T : Polynomial Nat)

def raw {n : Nat} (a : Transcript (P.eval n)) (x : Transcript n) := beforeInput (List.ofFn x) a

private def ask {n : Nat} (x : Transcript n) (b : Bool) (v : Word) :=
  pack (input x) b (List.ofFn (takeBits (3*(n+1)) v))

private def questions (n : Nat) (a : Transcript (P.eval n)) (g : Answers) (x : Transcript n) :=
  let w := raw P a x
  let out := compute C g w (T.eval n)
  insert (ask x true out) (insert (ask x false out) (calls C g w (T.eval n)))

private theorem questions_count (n : Nat) (a : Transcript (P.eval n)) (g : Answers)
    (x : Transcript n) : (questions C P T n a g x).card ≤ T.eval n + 2 := by
  have size : (calls C g (raw P a x) (T.eval n)).card ≤ T.eval n :=
    card_image_le.trans (by simp)
  exact (card_insert_le ..).trans (Nat.succ_le_succ
    ((card_insert_le ..).trans (Nat.succ_le_succ size)))

private def depth (n : Nat) := n + 1 + n + P.eval n + T.eval n * growth C + 5*(n+1)+3

private theorem questions_length (n : Nat) (a : Transcript (P.eval n)) (g : Answers)
    (x : Transcript n) {v : Word} (h : v ∈ questions C P T n a g x) :
    v.length < depth C P T n := by
  have short (b) (out) : (ask x b out).length < depth C P T n := by
    simp only [ask, pack, frame, List.length_append, List.length_cons, List.length_ofFn,
      unary_length, input_length, depth]
    omega
  rcases mem_insert.mp h with rfl | old
  · exact short _ _
  rcases mem_insert.mp old with rfl | old
  · exact short _ _
  have bd := length C g (raw P a x) (T.eval n) _ old
  simp only [raw, beforeInput, frame, List.length_append, unary_length, List.length_ofFn] at bd
  unfold depth
  omega

def scheme : Scheme where
  bits := P
  cost := T + 2
  depth := depth C P T
  queries n a g := univ.biUnion (questions C P T n a g)
  decision n a g x := (compute C g (raw P a x) (T.eval n)).headD false
  count := by
    intro n a g
    refine card_biUnion_le.trans ?_
    simpa [Transcript] using sum_le_card_nsmul univ
      (fun x => (questions C P T n a g x).card) (T.eval n + 2)
      (fun x _ => questions_count C P T n a g x)
  length := by
    intro n a g v h
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp h
    exact questions_length C P T n a g x hx
  stable := by
    intro n a g f agree
    have eq (x : Transcript n) := stable C g (raw P a x) (T.eval n) f
      (fun q h => agree q (mem_biUnion.mpr
        ⟨x, mem_univ _, mem_insert_of_mem (mem_insert_of_mem h)⟩))
    have same : questions C P T n a g = questions C P T n a f := by
      funext x
      simp only [questions, (eq x).1, (eq x).2]
    exact ⟨congrArg (Finset.biUnion univ) same, funext fun x =>
      congrArg (fun u : Word => u.headD false) (eq x).2⟩

variable (F : Rule) (D : Data)

def solved (n : Nat) (a : Transcript (P.eval n)) (x : Transcript n) :=
  compute C (oracle F D) (raw P a x) (T.eval n) = List.ofFn (key D (input x))

theorem solved_found (n : Nat) (a : Transcript (P.eval n)) (x : Transcript n)
    (ok : solved C P T F D n a x) : found F D (scheme C P T) n a x := by
  let b := value F D (input x)
  let out := compute C (oracle F D) (raw P a x) (T.eval n)
  refine ⟨ask x b out, mem_biUnion.mpr ⟨x, mem_univ _, ?_⟩,
    addr_pack _ _ _, (read F D (input x) b _).mpr ⟨rfl,?_⟩⟩
  · cases b <;> simp [questions, out]
  · have e : out = List.ofFn (key D (input x)) := ok
    rw [e, ← input_length x, prefix_list]

abbrev Programs := Model × Polynomial Nat × Polynomial Nat

theorem programs_countable : Countable Programs := by
  let _ := model_countable
  let _ := poly_countable
  infer_instance

/-- Without restricting the label rule, the lower bound applies to all
clocked finite machines, even when a different string of advice may be
chosen at each length. -/
theorem machines : ∃ E : Data, ∀ (C : Model) (P T Q : Polynomial Nat) (floor : Nat),
    ∃ n ≥ floor, ∀ a : Transcript (P.eval n),
      (∃ x : Transcript n, (compute C (oracle F E) (raw P a x) (T.eval n)).headD false ≠
        value F E (input x)) ∧
      eventCount _ (solved C P T F E n a) ≤ P.eval n ∧
      Q.eval n * eventCount _ (solved C P T F E n a) < 2^n := by
  let _ := programs_countable
  obtain ⟨E, fail⟩ := diagonal F (fun i : Programs => scheme i.1 i.2.1 i.2.2)
  refine ⟨E, fun C P T Q floor => ?_⟩
  obtain ⟨n, hn, bad⟩ := fail (C,P,T) Q floor
  refine ⟨n,hn,fun a => ?_⟩
  obtain ⟨miss, small, rate⟩ := bad a
  have le := eventCount_mono (solved_found C P T F E n a)
  refine ⟨?_, le.trans small, (Nat.mul_le_mul_left _ le).trans_lt rate⟩
  by_contra! h
  exact miss (funext fun x => (h x).trans (input_value F E x))

end
end NPOracle.H2Closure.Layered
