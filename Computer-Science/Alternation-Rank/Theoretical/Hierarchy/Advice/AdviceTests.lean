import Theoretical.Hierarchy.Advice.TimedAdvice
import Theoretical.Hierarchy.Advice.AdviceTable

namespace NPOracle.TodaExistential.Timed

open BitEmit RawSATBatch SATQueryCertificate BinaryResidue
  PaddedBatch PaddedBatch.Uniform

theorem unary_bound {f : Nat → Nat}
    (h : Counts (id : List Bool → List Bool) (fun w => f w.length)) :
    ∃ p : Polynomial Nat, ∀ n : Nat, f n ≤ p.eval n := by
  obtain ⟨p,hp⟩ := h.bound
  exact ⟨p,fun n => by simpa using hp (List.replicate n false)⟩

theorem prefix_onto {m n : Nat} (h : m ≤ n) : Function.Surjective (padCoinPrefix h) :=
  Decode.front_onto h (Decode.bits_onto m)

theorem prefix_writer {X : Type} {s : X → List Bool} {m n : X → Nat} (hm : Counts s m)
    (le : ∀ a, m a ≤ n a) (b : ∀ a, Transcript (n a)) (hb : Writes s (fun a => List.ofFn (b a))) :
    Writes s (fun a => List.ofFn (padCoinPrefix (le a) (b a))) := by
  apply Writes.digits hm
  exact Tests.digit (f := fun z : Rows m => b z.1) (hb.row m)
    (fun z => z.2.castLE (le z.1)) (Counts.column s m)

theorem advice_of_tests {L : List Bool → Prop} {d k : Nat → Nat}
    (test : ∀ n, Transcript n → Transcript (d n) → Bool → Transcript (k n) → Bool)
    (size : ∀ {X : Type} {s : X → List Bool} {n : X → Nat}, Counts s n →
      Counts s (fun z => d (n z)) ∧ Counts s (fun z => k (n z)))
    (timed : ∀ {X : Type} {s : X → List Bool} {n : X → Nat}
      (x : ∀ z, Transcript (n z)) (a : ∀ z, Transcript (d (n z))) (b : X → Bool)
      (y : ∀ z, Transcript (k (n z))), Counts s n → Writes s (fun z => List.ofFn (x z)) →
        Writes s (fun z => List.ofFn (a z)) → Tests s b → Writes s (fun z => List.ofFn (y z)) →
        Tests s (fun z => test (n z) (x z) (a z) (b z) (y z)))
    (exactness : ∀ n, ∃ a, ∀ x b, (∃ y, test n x a b y = true) ↔
      b = BitOracleTime.characteristic L (List.ofFn x)) :
    TwoSidedAdvice L := by
  obtain ⟨rows,ev⟩ := size (Writes.input (id : List Bool → List Bool)).length
  obtain ⟨a,ha⟩ := unary_bound rows
  obtain ⟨p,hp⟩ := unary_bound ev
  obtain ⟨hx,hr,hg,he⟩ := parse (a := a.eval) (p := p.eval)
  have hn : Counts (input (a := a.eval) (p := p.eval)) Sigma.fst :=
    hx.length.same (fun _ => List.length_ofFn)
  obtain ⟨ar,pr⟩ := size hn
  have readRow := prefix_writer ar (fun z => ha z.1) (fun z => z.2.2.1) hr
  have readProof := prefix_writer pr (fun z => hp z.1) (fun z => z.2.2.2.2) he
  obtain ⟨V,hV⟩ := timed (fun z => z.2.1) _ (fun z => z.2.2.2.1) _ hn hx readRow hg readProof
  refine ⟨a,p,V,fun n => ?_⟩
  obtain ⟨data,hdata⟩ := exactness n
  obtain ⟨row,hr⟩ := prefix_onto (ha n) data
  refine ⟨row,fun x b => ?_⟩
  rw [← hdata x b, (prefix_onto (hp n)).exists (p := fun y => test n x data b y = true)]
  refine exists_congr fun y => ?_
  have e := hV ⟨n,x,row,b,y⟩
  change V.generate (certificateInput _ _ _ _) =
    [test n x (padCoinPrefix (ha n) row) b (padCoinPrefix (hp n) y)] at e
  rw [e,hr]
  simp

end NPOracle.TodaExistential.Timed
