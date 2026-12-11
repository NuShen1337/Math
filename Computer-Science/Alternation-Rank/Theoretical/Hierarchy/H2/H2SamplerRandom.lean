import Theoretical.Hierarchy.H2.H2SamplerHash

namespace NPOracle.H2Lowness.ParityFilter.Probe.Sampler

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed BinaryResidue LocalCert
open AdaptiveSATBlocks (readTable readPair)

variable {X : Type} {s : X → List Bool} {k d : X → Nat}

theorem dot_timed (hd : Counts s d) (u v : ∀ z, Transcript (d z))
    (hu : Writes s (fun z => List.ofFn (u z))) (hv : Writes s (fun z => List.ofFn (v z))) :
    Tests s (fun z => xorDot (u z) (v z)) := by
  have a := Tests.digit (f := fun z : Rows d => u z.1) (hu.row d) (fun z => z.2) (Counts.column s d)
  have b := Tests.digit (f := fun z : Rows d => v z.1) (hv.row d) (fun z => z.2) (Counts.column s d)
  have c := Counts.bits hd (fun z j => u z j && v z j) (a.and b)
  exact ((c.mod (Counts.constant s 2)).equal (Counts.constant s 1)).same fun z => by
    rw [BatchAdvice.countBits, List.sum_ofFn]
    rfl

theorem expand_timed (hk : Counts s k) (hd : Counts s d)
    (h : ∀ z, Matrix (k z) (d z)) (v : ∀ z, Transcript (d z))
    (hm : Writes s (fun z => List.ofFn (h z).1))
    (hb : Writes s (fun z => List.ofFn (h z).2))
    (hv : Writes s (fun z => List.ofFn (v z))) :
    Writes s (fun z => List.ofFn (expand (h z) (v z))) := by
  apply Writes.digits hk
  have a := Tests.digit (f := fun z : Rows k => (h z.1).2) (hb.row k) (fun z => z.2) (Counts.column s k)
  have row := Writes.subrow (hd.row k) (bits := fun z => (h z.1).1)
    (hm.row k) (fun z => z.2) (Counts.column s k)
  exact a.xor (dot_timed (hd.row k) _ (fun z => v z.1) row (hv.row k))

/-- A sampler may use any polynomial number of random bits, independent
of the length of the challenge it supplies. -/
structure Wide (D : Probe) where
  bits : Polynomial Nat
  random : Nat → Nat
  size : ∀ {A : Type} {s : A → List Bool} {m : A → Nat},
    Counts s m → Counts s (fun i => random (m i))
  draw : (m : Nat) → Nat → Transcript (bits.eval m) → Transcript (random m) →
    Transcript (D.coins m) × Transcript (D.proof m)
  timed : ∀ {A : Type} {s : A → List Bool} {m t : A → Nat},
    Counts s m → Counts s t → ∀ (a : ∀ i, Transcript (bits.eval (m i)))
      (r : ∀ i, Transcript (random (m i))),
    Writes s (fun i => List.ofFn (a i)) → Writes s (fun i => List.ofFn (r i)) →
    Writes s (fun i => List.ofFn (draw (m i) (t i) (a i) (r i)).1) ∧
    Writes s (fun i => List.ofFn (draw (m i) (t i) (a i) (r i)).2)

variable {D : Probe}

def wide (G : Sampler D) : Wide D where
  bits := G.bits
  random := D.coins
  size hm := (D.sizes hm).1
  draw := G.draw
  timed hm ht := G.timed hm ht

end NPOracle.H2Lowness.ParityFilter.Probe.Sampler

namespace NPOracle.H2Lowness.ParityFilter.Probe.Sampler.Wide

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed BinaryResidue LocalCert
open AdaptiveSATBlocks (readPair)

variable {D : Probe} (G : Wide D)

def tape (m t : Nat) (a : Transcript (G.bits.eval m)) (r : Transcript (G.random m)) :=
  (G.draw m t a r).1

def run (m t : Nat) (a : Transcript (G.bits.eval m)) (r : Transcript (G.random m)) :=
  let pair := G.draw m t a r
  D.test m t pair.1 pair.2

def meets (P : Polynomial Nat) (m t : Nat) : Prop :=
  ∃ a, Fintype.card (Transcript (D.coins m)) * 2^(G.random m) ≤
    P.eval m * overlap (G.run m t a) (G.tape m t a)

private def width (m : Nat) := G.bits.eval m + (G.random m * D.coins m + G.random m)

private theorem size_key {X : Type} {s : X → List Bool} {m : X → Nat} (hm : Counts s m) :
    Counts s (fun z => G.width (m z)) :=
  (hm.eval G.bits).add (((G.size hm).mul (D.sizes hm).1).add (G.size hm))

private def decode {m : Nat} (v : Transcript (G.width m)) :
    Transcript (G.bits.eval m) × Matrix (G.random m) (D.coins m) :=
  let w := readPair (m := G.bits.eval m) (n := G.random m * D.coins m + G.random m) v
  (w.1, readPair w.2)

private theorem decode_onto (m : Nat) : Function.Surjective (G.decode (m := m)) := by
  rintro ⟨a, h⟩
  obtain ⟨w, hw⟩ := pair_onto_bits _ _ h
  obtain ⟨v, hv⟩ := pair_onto_bits _ _ (a, w)
  exact ⟨v, by simp [decode, hv, hw]⟩

private def short (Q : Polynomial Nat) (le : ∀ m, G.width m ≤ Q.eval m) : Sampler D where
  bits := Q
  draw m t b r :=
    let key := G.decode (padCoinPrefix (le m) b)
    G.draw m t key.1 (expand key.2 r)
  timed := by
    intro X s m t hm ht b r hb hr
    have v := prefix_writer (G.size_key hm) (fun z => le (m z)) b hb
    obtain ⟨ha, hw⟩ := Writes.blocks (n := fun z => G.random (m z) * D.coins (m z) + G.random (m z))
      (hm.eval G.bits) v
    have hk := G.size hm
    have hd := (D.sizes hm).1
    obtain ⟨hx, hy⟩ := Writes.blocks (n := fun z => G.random (m z)) (hk.mul hd) hw
    let key z := G.decode (padCoinPrefix (le (m z)) (b z))
    have e := expand_timed hk hd (fun z => (key z).2) r hx hy hr
    exact G.timed hm ht _ _ ha e

/-- One polynomial-size key holds the old key, matrix and translation.
The same compiled machine works uniformly for all lengths and tags. -/
theorem compile :
    ∃ S : Sampler D, ∀ P m t, G.meets P m t → S.hits (2 * P) m t := by
  obtain ⟨Q, le⟩ := unary_bound (f := G.width) (G.size_key (Writes.input id).length)
  refine ⟨G.short Q le, ?_⟩
  rintro P m t ⟨a, ok⟩
  obtain ⟨h, enough⟩ := restrict_rate _ _ ok
  obtain ⟨v, hv⟩ := G.decode_onto m (a, h)
  obtain ⟨b, hb⟩ := prefix_onto (le m) v
  refine ⟨b, ?_⟩
  let key := G.decode (padCoinPrefix (le m) b)
  change _ ≤ (2 * P).eval m * eventCount _ (outputs
    (G.run m t key.1 ∘ expand key.2) (G.tape m t key.1 ∘ expand key.2))
  have he : key = (a, h) := by unfold key; rw [hb, hv]
  rw [he, eval_mul, eval_ofNat]
  exact enough

end NPOracle.H2Lowness.ParityFilter.Probe.Sampler.Wide

namespace NPOracle.H2Lowness.ParityFilter.Probe.Sampler

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed BinaryResidue LocalCert

theorem overlap_same {d : Nat} (f : Transcript d → Bool) (out : Transcript d → Transcript d) :
    overlap f out = 2^d * eventCount _ (outputs f out) := by
  classical
  rw [eventCount, Finset.card_filter, Finset.mul_sum, overlap]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h : Fintype.card (Transcript d) = 2^d := by simp [Transcript]
  rw [h]
  by_cases pos : outputs f out r
  · rw [ite_eq_left pos, mul_one]
    obtain ⟨z, p⟩ := pos
    apply min_eq_left
    apply Nat.le_mul_of_pos_right
    rw [eventCount_card, Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨z, p⟩⟩
  rw [ite_eq_right pos, mul_zero]
  have n := not_exists.mp pos
  simp [eventCount, n]

theorem wide_iff {D : Probe} (G : Sampler D) (P : Polynomial Nat) (m t : Nat) :
    G.wide.meets P m t ↔ G.hits P m t := by
  unfold Wide.meets hits
  apply exists_congr
  intro a
  change _ * 2^(D.coins m) ≤ _ * overlap (G.run m t a) (G.tape m t a) ↔ _
  rw [overlap_same, mul_comm (2^_), ← mul_assoc, Nat.mul_le_mul_right_iff (by positivity)]

end NPOracle.H2Lowness.ParityFilter.Probe.Sampler

namespace NPOracle.H2Closure

open BitOracleCount TodaExistential.Timed H2Lowness H2Lowness.ParityFilter Polynomial

/-- The seed can be longer than the challenge. The required quantity
is the common mass of the successful output law with the uniform law. -/
theorem parity_overlap_filter (h : InBPPNPBatch parityLanguage) :
    ∃ (tags : Polynomial Nat) (full : Nat → Nat → Prop) (base : Nat → Nat) (D : Probe),
      (∀ m, base m < tags.eval m ∧ full m (base m) ∧ ∀ r, D.direct.accepts m (base m) r) ∧
      ∀ G : Probe.Sampler.Wide D.direct, ∀ P : Polynomial Nat, ∀ n : Nat,
        (∀ m, n ≤ m → G.meets P m (base m)) →
        (∃ pick, InSigmaTwo (language pick) ∧ (∀ m t, pick m t → full m t) ∧
          (∀ m, pick m (base m)) ∧ ∀ L, InPH L → Uses tags pick L) ∧ H2Collapse := by
  obtain ⟨tags, full, base, D, good, use⟩ := parity_sampler_filter h
  refine ⟨tags, full, base, D, good, ?_⟩
  intro G P n ok
  obtain ⟨S, hs⟩ := G.compile
  exact use S (2 * P) n fun m ge => hs _ _ _ (ok m ge)

end NPOracle.H2Closure
