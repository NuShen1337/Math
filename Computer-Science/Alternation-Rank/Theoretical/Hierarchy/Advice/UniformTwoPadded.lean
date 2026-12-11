import Theoretical.Hierarchy.Toda.TodaUniformTwo
import Theoretical.Hierarchy.Advice.AdviceTests

namespace NPOracle.TodaExistential.Timed.UniformTwo

open BitOracleTime SATQueryCertificate RawSATBatch BitEmit BinaryResidue

/-- The two lengths can be computed in unary. The padded verifier
recomputes them from the original word and ignores both suffixes. -/
theorem padded {L : List Bool → Prop} {p q : Nat → Nat}
    (hp : Counts (id : List Bool → List Bool) (fun w => p w.length))
    (hq : Counts (id : List Bool → List Bool) (fun w => q w.length))
    (test : (w : List Bool) → Transcript (p w.length) → Transcript (q w.length) → Bool)
    (ht : ∀ {A : Type} {s : A → List Bool} (w : A → List Bool)
      (x : ∀ a, Transcript (p (w a).length)) (y : ∀ a, Transcript (q (w a).length)),
      Writes s w → Writes s (fun a => List.ofFn (x a)) → Writes s (fun a => List.ofFn (y a)) →
        Tests s (fun a => test (w a) (x a) (y a)))
    (h : ∀ w, L w ↔ ∃ x, ∀ y, test w x y = true) : InSigmaTwo L := by
  obtain ⟨r,hr⟩ := unary_bound hp
  obtain ⟨t,hq'⟩ := unary_bound hq
  refine from_tests t r (fun w x y =>
    test w (padCoinPrefix (hr w.length) x) (padCoinPrefix (hq' w.length) y)) ?_ ?_
  · let D := Σ w : List Bool, Transcript (r.eval w.length) × Transcript (t.eval w.length)
    let src := fun a : D => beforeInput (beforeInput a.1 a.2.1) a.2.2
    obtain ⟨hux,hy⟩ := read_frame (w := fun a : D => beforeInput a.1 a.2.1)
      (r := fun a => List.ofFn a.2.2) (Writes.input src)
    obtain ⟨hw,hx⟩ := read_frame (w := fun a : D => a.1) (r := fun a => List.ofFn a.2.1) hux
    have px := prefix_writer (hp.pull Sigma.fst hw) (fun a => hr a.1.length) (fun a => a.2.1) hx
    have py := prefix_writer (hq.pull Sigma.fst hw) (fun a => hq' a.1.length) (fun a => a.2.2) hy
    exact ht Sigma.fst _ _ hw px py
  · intro w
    rw [h]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨u,hu⟩ := prefix_onto (hr w.length) x
      exact ⟨u,fun v => hu.symm ▸ hx (padCoinPrefix (hq' w.length) v)⟩
    · rintro ⟨x,hx⟩
      refine ⟨padCoinPrefix (hr w.length) x,fun y => ?_⟩
      obtain ⟨v,rfl⟩ := prefix_onto (hq' w.length) y
      exact hx v

end NPOracle.TodaExistential.Timed.UniformTwo
