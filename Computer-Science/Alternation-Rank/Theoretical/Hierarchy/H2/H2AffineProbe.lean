import Theoretical.Hierarchy.H2.H2ParityFilter
import Theoretical.Hierarchy.H2.H2LownessReplay

namespace NPOracle.H2Lowness

/-- One event on the sample tapes controls every threshold at once.
Below the central threshold the true bit has a proof. Above its lower
margin every certified bit is right. Beyond the upper margin no bit
has a proof. -/
def Calibrated (center margin tag : Nat) (truth bit : Bool) (acc : Prop) : Prop :=
  (tag ≤ center → bit = truth → acc) ∧
  (center - margin ≤ tag → acc → bit = truth) ∧ (acc → tag ≤ center + margin)

namespace ParityFilter

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed BinaryResidue
open AdaptiveSATBlocks (readPair)

/-- A public-coin test on a length and an integer threshold.
Both parameters are presented in unary. The verifier receives no advice. -/
structure Probe where
  coins : Nat → Nat
  proof : Nat → Nat
  test : (m : Nat) → Nat → Transcript (coins m) → Transcript (proof m) → Bool
  sizes : ∀ {A : Type} {s : A → List Bool} {m : A → Nat}, Counts s m →
    Counts s (fun a => coins (m a)) ∧ Counts s (fun a => proof (m a))
  timed : ∀ {A : Type} {s : A → List Bool} {m t : A → Nat},
    Counts s m → Counts s t → ∀ (x : ∀ a, Transcript (coins (m a))) (y : ∀ a, Transcript (proof (m a))),
    Writes s (fun a => List.ofFn (x a)) → Writes s (fun a => List.ofFn (y a)) →
    Tests s (fun a => test (m a) (t a) (x a) (y a))

namespace Probe
variable (D : Probe)

def accepts (m t : Nat) (r : Transcript (D.coins m)) : Prop :=
  ∃ z, D.test m t r z = true

def high (m t : Nat) : Prop :=
  3 * eventCount _ (fun r => ¬ D.accepts m t r) ≤ Fintype.card (Transcript (D.coins m))

def low (m t : Nat) : Prop :=
  3 * eventCount _ (D.accepts m t) ≤ Fintype.card (Transcript (D.coins m))

/-- The answer on probabilities strictly between 1/3 and 2/3 is unrestricted. -/
def Separates (pick : Nat → Nat → Prop) : Prop :=
  (∀ m t, D.high m t → pick m t) ∧ (∀ m t, D.low m t → ¬ pick m t)

def amplified (m t : Nat) := fgmTest (D.coins m) (D.proof m) (D.test m t)

theorem amplified_timed {A : Type} {s : A → List Bool} {m t : A → Nat}
    (hm : Counts s m) (ht : Counts s t)
    (x : ∀ a, Transcript (fgmCoins (D.coins (m a))))
    (y : ∀ a, Transcript (fgmProof (D.coins (m a)) (D.proof (m a))))
    (hx : Writes s (fun a => List.ofFn (x a))) (hy : Writes s (fun a => List.ofFn (y a))) :
    Tests s (fun a => D.amplified (m a) (t a) (x a) (y a)) := by
  obtain ⟨hc, hp⟩ := D.sizes hm
  refine fgmTest_writer hc hp (fun a => D.test (m a) (t a)) ?_ x hx y hy
  intro Y r u v w hu hv hw
  exact D.timed (hm.pull u hu) (ht.pull u hu) v w hv hw

theorem complete {m t : Nat} (h : D.high m t) :
    ∀ x, ∃ y, D.amplified m t x y = true := by
  apply (fgmTest_correct (D.test m t) true ?_).1 rfl
  simpa [high, accepts] using h

theorem sound {m t : Nat} (h : D.low m t) :
    4 * eventCount _ (fun x => ∃ y, D.amplified m t x y = true) ≤
      Fintype.card (Transcript (fgmCoins (D.coins m))) := by
  apply (fgmTest_correct (D.test m t) false ?_).2 rfl
  unfold low accepts at h
  simpa using h

theorem gap_pi_two :
    ∃ pick, InPiTwo (language pick) ∧ D.Separates pick := by
  let pick (m t : Nat) := ∀ x, ∃ y, D.amplified m t x y = true
  refine ⟨pick, coverage_pi_two (p := fun m => fgmCoins (D.coins m))
    (q := fun m => fgmProof (D.coins m) (D.proof m)) ?_ D.amplified D.amplified_timed,
    fun _ _ => D.complete, ?_⟩
  · intro A s m hm
    obtain ⟨hc, hp⟩ := D.sizes hm
    exact fgm_counts hc hp
  · intro m t low pass
    classical
    have bad := D.sound low
    have e : eventCount _ (fun x => ∃ y, D.amplified m t x y = true) =
        Fintype.card (Transcript (fgmCoins (D.coins m))) := by
      simp [eventCount, show ∀ x, ∃ y, D.amplified m t x y = true from pass]
    rw [e] at bad
    have pos := Fintype.card_pos (α := Transcript (fgmCoins (D.coins m)))
    omega

end Probe

def reference (m : Nat) := List.replicate (m + 15) true

/-- The sampling test uses one fixed word. At a positive threshold t,
ask for either bit at the stricter threshold t + margin. -/
def referenceProbe (V : Generator) (c p : Polynomial Nat) (margin : Nat → Nat)
    (hmarg : Counts (id : List Bool → List Bool) (fun w => margin w.length)) : Probe where
  coins m := c.eval (reference m).length
  proof m := 1 + p.eval (reference m).length
  test m t r z :=
    let pair := readPair (m := 1) (n := p.eval (reference m).length) z
    decide (t = 0) || decide (V.generate (frame (reference m)
      (frame (ThresholdEncoding.unary (t + margin (reference m).length))
        (pair.1 0 :: frame (List.ofFn r) (List.ofFn pair.2)))) = [true])
  sizes := by
    intro A s m hm
    have hw : Writes s (fun a => reference (m a)) := hm.add (Counts.constant _ 15)
    exact ⟨hw.length.eval c, (Counts.constant _ 1).add (hw.length.eval p)⟩
  timed := by
    intro A s m t hm ht r z hr hz
    have hw : Writes s (fun a => reference (m a)) := hm.add (Counts.constant _ 15)
    obtain ⟨hb, hy⟩ := Writes.blocks (n := fun a => p.eval (reference (m a)).length)
      (Counts.constant s 1) hz
    have bit := Tests.digit hb (fun _ => 0) (Counts.constant _ 0)
    have tag := ht.add (hmarg.pull (fun a => reference (m a)) hw)
    have input := hw.pair (tag.unary.pair (bit.append (hr.pair hy)))
    exact (ht.equal (Counts.constant _ 0)).or
      ((input.map (g := V.generate) ⟨V, rfl⟩).equalWord (Writes.fixed _ [true]))

theorem reference_bounds (V : Generator) (c p : Polynomial Nat) (margin : Nat → Nat)
    (hmarg : Counts (id : List Bool → List Bool) (fun w => margin w.length))
    (B : Polynomial Nat) (adv : ∀ n, Fin (B.eval n))
    (ok : ∀ w : List Bool,
      3 * eventCount (Transcript (c.eval w.length)) (fun r => ¬ ∀ (t : Nat) (b : Bool),
        Calibrated (adv w.length).val (margin w.length) t (characteristic BitOracleCount.parityLanguage w) b
          (∃ y : Transcript (p.eval w.length), V.generate (frame w (frame (ThresholdEncoding.unary t)
            (b :: frame (List.ofFn r) (List.ofFn y)))) = [true])) ≤
        Fintype.card (Transcript (c.eval w.length))) (m : Nat) :
    let D := referenceProbe V c p margin hmarg
    D.high m ((adv (m + 15)).val - margin (m + 15)) ∧
      ∀ t, (adv (m + 15)).val < t → D.low m t := by
  let w := reference m
  have len : w.length = m + 15 := List.length_replicate
  intro D
  rw [← len]
  constructor
  · unfold Probe.high
    refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r fail good => ?_)).trans (ok w)
    apply fail
    let t := (adv w.length).val - margin w.length
    by_cases h : t = 0
    · refine ⟨fun _ => false, ?_⟩
      simp only [D, referenceProbe, Bool.or_eq_true, decide_eq_true_eq]
      exact .inl h
    · have fit : t + margin w.length ≤ (adv w.length).val := by omega
      obtain ⟨y, hy⟩ := (good _ _).1 fit rfl
      obtain ⟨z, hz⟩ := pair_onto_bits 1 _ (fun _ => characteristic BitOracleCount.parityLanguage w, y)
      refine ⟨z, ?_⟩
      simp only [D, referenceProbe, hz, Bool.or_eq_true, decide_eq_true_eq]
      exact .inr hy
  · intro t ht
    unfold Probe.low
    refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r pass good => ?_)).trans (ok w)
    obtain ⟨z, hz⟩ := pass
    simp only [D, referenceProbe, Bool.or_eq_true, decide_eq_true_eq] at hz
    rcases hz with h | h
    · omega
    · have bad := (good (t + margin w.length)
        ((readPair (m := 1) (n := p.eval w.length) z).1 0)).2.2
          ⟨(readPair (m := 1) (n := p.eval w.length) z).2, h⟩
      omega

end ParityFilter
end NPOracle.H2Lowness

