import Theoretical.Hierarchy.Advice.PublicProof
import Theoretical.Hierarchy.Advice.UniformParityMatrix

namespace NPOracle.TodaExistential.Timed

open BitEmit BitOracleTime SATQueryCertificate RawSATBatch AdaptiveSATBlocks

namespace ShiftBatch

variable (P : AdviceTable) (B : ShiftBatch)

open BinaryResidue PaddedBatch

private theorem shorten {m n : Nat} (h : m ≤ n) (x : Transcript n) :
    (List.ofFn x).take m = List.ofFn (padCoinPrefix h x) := by
  apply List.ext_getElem
  · simp [min_eq_left h]
  · intro i left right
    rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
    rfl

theorem covering_rows {O : List Bool → Prop}
    (cover : ∀ (w : List Bool) (row : Transcript (P.advice.eval w.length)),
      ∃ y : Transcript (P.proofSize.eval w.length), P.verifier.generate
        (certificateInput w (List.ofFn row) (characteristic O w) (List.ofFn y)) = [true]) :
    Covering P O := by
  intro m a w h
  have hr := nat_polynomial_eval_monotone P.advice h
  have hy := nat_polynomial_eval_monotone P.proofSize h
  let data := readTable (m := m+1) (n := P.advice.eval m) a ⟨w.length,Nat.lt_succ_of_le h⟩
  obtain ⟨y,hey⟩ := cover w (padCoinPrefix hr data)
  obtain ⟨u,rfl⟩ := prefix_onto hy y
  refine ⟨u,?_⟩
  simp only [AdviceTable.check,dite_eq_left h,decide_eq_true_eq]
  rw [shorten hr,shorten hy]
  exact hey

private theorem port {a p : Polynomial Nat} {V : Generator}
    {test : (w : List Bool) → Bool → Transcript (a.eval w.length) → Transcript (p.eval w.length) → Bool}
    (run : ∀ w b t y, V.generate (certificateInput w (List.ofFn t) b (List.ofFn y)) =
      [test w b t y]) {O : List Bool → Prop}
    (works : ∀ n, ∃ t : Transcript (a.eval n), ∀ (w : List Bool) (e : w.length = n) b,
      (∃ y, test w b (e.symm ▸ t) y = true) ↔ b = characteristic O w) :
    (AdviceTable.mk a p V).Correct O := by
  intro n
  obtain ⟨t,ok⟩ := works n
  have each (w : List Bool) (e : w.length = n) (b : Bool) :
      (∃ y : Transcript (p.eval n), V.generate (certificateInput w (List.ofFn t) b
        (List.ofFn y)) = [true]) ↔ b = characteristic O w := by
    subst n
    simpa only [run,List.cons.injEq,and_true] using ok w rfl b
  exact ⟨t,fun x b => each _ List.length_ofFn b⟩

/-- Compile a public test with perfect completeness and only one
simultaneously sound public string per length into a covering table. -/
theorem covering_of_tests {O : List Bool → Prop} {d k : Nat → Nat}
    (hd : Counts (id : List Bool → List Bool) (fun w => d w.length))
    (hk : Counts (id : List Bool → List Bool) (fun w => k w.length))
    (test : (w : List Bool) → Bool → Transcript (d w.length) → Transcript (k w.length) → Bool)
    (timed : ∀ {X : Type} {s : X → List Bool} (w : X → List Bool) (b : X → Bool)
      (t : ∀ z, Transcript (d (w z).length)) (y : ∀ z, Transcript (k (w z).length)),
      Writes s w → Tests s b → Writes s (fun z => List.ofFn (t z)) →
      Writes s (fun z => List.ofFn (y z)) → Tests s (fun z => test (w z) (b z) (t z) (y z)))
    (complete : ∀ w t, ∃ y, test w (characteristic O w) t y = true)
    (sound : ∀ n, ∃ t : Transcript (d n), ∀ (w : List Bool) (e : w.length = n) b y,
      test w b (e.symm ▸ t) y = true → b = characteristic O w) :
    ∃ R : AdviceTable, R.Correct O ∧ Covering R O := by
  obtain ⟨a,ha⟩ := unary_bound hd
  obtain ⟨p,hp⟩ := unary_bound hk
  let f := fun (w : List Bool) (b : Bool) (t : Transcript (a.eval w.length))
    (y : Transcript (p.eval w.length)) => test w b (padCoinPrefix (ha w.length) t)
      (padCoinPrefix (hp w.length) y)
  let X := Σ w : List Bool, Transcript (a.eval w.length) × Bool × Transcript (p.eval w.length)
  let s := fun z : X => certificateInput z.1 (List.ofFn z.2.1) z.2.2.1 (List.ofFn z.2.2.2)
  obtain ⟨hw,rest⟩ := read_frame (s := s) (w := Sigma.fst) (r := fun z =>
    frame (List.ofFn z.2.1) (z.2.2.1 :: List.ofFn z.2.2.2)) (Writes.input s)
  obtain ⟨hr,tail⟩ := read_frame (s := s) (w := fun z => List.ofFn z.2.1)
    (r := fun z => z.2.2.1 :: List.ofFn z.2.2.2) rest
  have ht := prefix_writer (hd.pull Sigma.fst hw) (fun z => ha z.1.length) (fun z => z.2.1) hr
  have hy := prefix_writer (hk.pull Sigma.fst hw) (fun z => hp z.1.length) (fun z => z.2.2.2)
    (tail.drop (Counts.constant s 1))
  obtain ⟨V,hV⟩ := timed Sigma.fst (fun z => z.2.2.1) _ _ hw tail.head ht hy
  have run (w : List Bool) b t y :
      V.generate (certificateInput w (List.ofFn t) b (List.ofFn y)) = [f w b t y] :=
    hV ⟨w,t,b,y⟩
  have honest (w : List Bool) t : ∃ y, f w (characteristic O w) t y = true := by
    obtain ⟨v,hv⟩ := complete w (padCoinPrefix (ha w.length) t)
    obtain ⟨u,hu⟩ := prefix_onto (hp w.length) v
    exact ⟨u,by unfold f; rw [hu,hv]⟩
  refine ⟨⟨a,p,V⟩,port (test := f) run ?_,covering_rows _ ?_⟩
  · intro n
    obtain ⟨t,good⟩ := sound n
    obtain ⟨r,hr⟩ := prefix_onto (ha n) t
    refine ⟨r,fun w e b => ?_⟩
    subst n
    constructor
    · rintro ⟨v,hv⟩
      unfold f at hv
      rw [hr] at hv
      exact good w rfl b _ hv
    · rintro rfl
      exact honest w r
  · intro w t
    obtain ⟨y,h⟩ := honest w t
    exact ⟨y,(run w _ t y).trans (congrArg (fun b => [b]) h)⟩

end ShiftBatch

end NPOracle.TodaExistential.Timed
