import Theoretical.Hierarchy.Advice.BaselineClock

namespace NPOracle.Baseline

open BitEmit Polynomial

/-- The advice fixes just the integer cutoff for the length. It is
supplied separately to a verifier timed even on arbitrary rows. -/
theorem advised_two_sided {n l : Polynomial Nat}
    (R : (w : List Bool) → Bool → Transcript (n.eval w.length) → Transcript (l.eval w.length) → Prop)
    (clock : Clocked R) (truth : List Bool → Bool) (k : Polynomial Nat)
    (cut : Nat → Nat) (a : Nat → ℝ) (pos : ∀ i, 0 < k.eval i)
    (bounded : ∀ i, cut i ≤ 3*(k.eval i)^2)
    (threshold : ∀ i j : Nat, cut i ≤ j ↔ a i * ((3*(k.eval i)^2 : Nat) : ℝ) ≤ (j : ℝ))
    (high : ∀ w : List Bool, a w.length + 1 / ((k.eval w.length : Nat) : ℝ) ≤ rate (R w (truth w)))
    (low : ∀ w : List Bool, rate (R w (!(truth w))) ≤ a w.length - 1 / ((k.eval w.length : Nat) : ℝ)) :
    AdvisedCoin truth := by
  let m := fun i => 3*(k.eval i)^2
  let M : Polynomial Nat := C 3 * k^2
  refine ⟨M,fun i => m i * n.eval i,fun i => m i + m i*l.eval i,
    (fun w row b => verify (m := m w.length) (R w b) row.length),
    ⟨M*n,by funext i; simp [M,m]⟩,⟨M+M*l,by funext i; simp [M,m]⟩,?_,?_⟩
  · intro X s w row b t e hw hr hb ht he
    have hm : Counts s (fun x => m (w x).length) :=
      (hw.length.eval M).same fun _ => by simp [M,m]
    exact verify_clock R clock w b t e hw hb hm hr.length ht he
  · intro i
    refine ⟨List.replicate (cut i) true,by simpa [M] using bounded i,fun w eq => ?_⟩
    subst i
    simp only [List.length_replicate]
    exact packed_two_sided (R w) (truth w) (a w.length) (k.eval w.length) (cut w.length)
      (pos _) (threshold _) (high w) (low w)

end NPOracle.Baseline
