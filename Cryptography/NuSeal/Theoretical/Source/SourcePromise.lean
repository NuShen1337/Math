import Theoretical.Source.SourceEncoding

/-!
# The original constant-solution promise and the unchanged source verifier

The YES/NO assumptions here are the input combinatorial promise, not a
source-hardness axiom. All bounds use the original generated radius and scale.
The degree-zero inclusion and projection are explicit; higher coefficients
cannot help a NO instance pass either implemented original-source check.
-/
namespace NuSeal.SourcePromise
open RingEncoding
open scoped BigOperators

def BinaryVector {r : Nat} (c : Fin r → Int) : Prop :=
  ∀ i, c i = 0 ∨ c i = 1

def Yes (N : Nat) {r t : Nat} (S : Fin t → Fin r → Int) : Prop :=
  ∃ c : Fin r → Int, BinaryVector c ∧
    (∀ j, rowEval S c j = 1) ∧ coeffNormSq c = (N / 16 : Nat)

def No (N : Nat) {r t : Nat} (S : Fin t → Fin r → Int) : Prop :=
  ∀ c : Fin r → Int, (∀ j, rowEval S c j = 1) → (N : Int) ≤ coeffNormSq c

/-- Include a constant integer vector in the full coefficient vector. -/
def constantLift {r : Nat} (d : Nat) (c : Fin r → Int) : Fin r → Fin d → Int :=
  fun i k => if k.val = 0 then c i else 0

@[simp] theorem constantLift_at_zero {r d : Nat} (hd : 0 < d)
    (c : Fin r → Int) (i : Fin r) : constantLift d c i ⟨0, hd⟩ = c i := by
  simp [constantLift]

theorem constantLift_norm {r d : Nat} (hd : 0 < d) (c : Fin r → Int) :
    vectorNormSq (constantLift d c) = coeffNormSq c := by
  unfold vectorNormSq coeffNormSq constantLift
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
  · simp
  · intro k _ hk
    have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
    simp [hk0]
  · simp

theorem constantLift_rows {r t d : Nat} (S : Fin t → Fin r → Int)
    (c : Fin r → Int) (hc : ∀ j, rowEval S c j = 1) :
    ∀ j k, rowEval S (fun i => constantLift d c i k) j = oneCoeffs d k := by
  intro j k
  by_cases hk : k.val = 0
  · simpa [constantLift, hk, oneCoeffs] using hc j
  · simp [constantLift, hk, oneCoeffs, rowEval]

/-- Elementary ceiling-root bound, valid for every N ≥ 16, not just dyadic N. -/
theorem rstar_square_le_quarter (N : Nat) (hN : 16 ≤ N) :
    4 * sourceRstar N ^ 2 ≤ N := by
  let R := sourceRstar N
  have hR : 0 < R := source_rstar_pos ⟨N, 0, 0⟩ hN
  by_cases hR1 : R = 1
  · change 4 * R ^ 2 ≤ N
    rw [hR1]
    omega
  have hprev : 16 * (R - 1) ^ 2 < N := by
    have h := sourceRstar_le_iff N (R - 1)
    change R ≤ R - 1 ↔ _ at h
    omega
  have h2 : 2 ≤ R := by omega
  have heq : R - 1 + 1 = R := by omega
  change 4 * R ^ 2 ≤ N
  nlinarith

/-- The generated original B₀ is ample for its own rounding denominator. -/
theorem generated_radius_ge_sixteen_rstar (N : Nat) (hN : 16 ≤ N) :
    let p := generatedSourceParameters N hN
    16 * p.rstar ≤ p.radius := by
  let p := generatedSourceParameters N hN
  have hw := generated_source_width_gt_twice_k N hN
  change 2 * (2 * N ^ 2) < p.width at hw
  have hB := ceilSqrt_square_upper (1024 * p.coefficientCount)
  change 1024 * (256 * p.width) ≤ p.radius ^ 2 at hB
  have hR := rstar_square_le_quarter N hN
  change 4 * p.rstar ^ 2 ≤ N at hR
  have hN2 : N ≤ N ^ 2 := by nlinarith
  change 16 * p.rstar ≤ p.radius
  nlinarith

/-- The exact ceiling-scale lies between its rational lower and upper bounds. -/
theorem sourceScale_bounds (B R : Nat) (hR : 0 < R) :
    3 * B ≤ 4 * R * sourceScale B R ∧
      4 * R * sourceScale B R ≤ 3 * B + 4 * R := by
  constructor
  · exact (ceilDiv_le_iff (3 * B) (4 * R) (sourceScale B R) (by omega)).mp
      (Nat.le_refl _)
  · have h := Nat.div_mul_le_self (3 * B + 4 * R - 1) (4 * R)
    unfold sourceScale ceilDiv
    rw [Nat.mul_comm] at h
    omega

/-- No altered radius is needed to accommodate a YES vector of weight N/16. -/
theorem generated_yes_budget (N : Nat) (hN : 16 ≤ N) :
    let p := generatedSourceParameters N hN
    (1 + (p.scale : Int) ^ 2) * (N / 16 : Nat) ≤ (p.radius : Int) ^ 2 := by
  let p := generatedSourceParameters N hN
  have hRpos : 0 < p.rstar := source_rstar_pos p hN
  have hround := sourceScale_bounds p.radius p.rstar hRpos
  change 3 * p.radius ≤ 4 * p.rstar * p.scale ∧
    4 * p.rstar * p.scale ≤ 3 * p.radius + 4 * p.rstar at hround
  have hBR := generated_radius_ge_sixteen_rstar N hN
  change 16 * p.rstar ≤ p.radius at hBR
  have hRN := (sourceRstar_le_iff N p.rstar).mp (Nat.le_refl _)
  have hweight : N / 16 ≤ p.rstar ^ 2 := by omega
  have hupper : p.rstar * (p.scale + 1) ≤ p.radius := by nlinarith [hround.2]
  have hu : (p.rstar : Int) * (p.scale + 1) ≤ p.radius := by exact_mod_cast hupper
  have hsquare : ((p.rstar : Int) * (p.scale + 1)) ^ 2 ≤ (p.radius : Int) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hu 2
  have hcross : 0 ≤ (p.rstar : Int) ^ 2 * p.scale := by positivity
  change (1 + (p.scale : Int) ^ 2) * (N / 16 : Nat) ≤ (p.radius : Int) ^ 2
  have hw' : ((N / 16 : Nat) : Int) ≤ (p.rstar : Int) ^ 2 := by exact_mod_cast hweight
  have hm := mul_le_mul_of_nonneg_left hw' (show 0 ≤ 1 + (p.scale : Int) ^ 2 by positivity)
  nlinarith

/-- The exact generated source threshold is strictly below the NO threshold. -/
theorem generated_no_budget (N : Nat) (hN : 16 ≤ N) :
    let p := generatedSourceParameters N hN
    (p.radius : Int) ^ 2 < (1 + (p.scale : Int) ^ 2) * N := by
  let p := generatedSourceParameters N hN
  have hRpos : 0 < p.rstar := source_rstar_pos p hN
  have hlow := (sourceScale_bounds p.radius p.rstar hRpos).1
  change 3 * p.radius ≤ 4 * p.rstar * p.scale at hlow
  have hl : 3 * (p.radius : Int) ≤ 4 * p.rstar * p.scale := by exact_mod_cast hlow
  have hlsq := pow_le_pow_left₀ (by positivity : (0 : Int) ≤ 3 * p.radius) hl 2
  have hR := rstar_square_le_quarter N hN
  have hr : 4 * (p.rstar : Int) ^ 2 ≤ N := by exact_mod_cast hR
  have hm := mul_le_mul_of_nonneg_right hr (sq_nonneg (p.scale : Int))
  have hNpos : (0 : Int) < N := by omega
  change (p.radius : Int) ^ 2 < (1 + (p.scale : Int) ^ 2) * N
  nlinarith [sq_nonneg (p.radius : Int)]

theorem generated_yes_core (N : Nat) (hN : 16 ≤ N) {r t d : Nat}
    (hd : 0 < d) (S : Fin t → Fin r → Int) (hyes : Yes N S) :
    ∃ c : Fin r → Int, BinaryVector c ∧
      CoefficientCoreRelation (generatedSourceParameters N hN).radius
        (generatedSourceParameters N hN).scale S (constantLift d c) := by
  obtain ⟨c, hbin, hrows, hweight⟩ := hyes
  refine ⟨c, hbin, constantLift_rows S c hrows, ?_⟩
  rw [constantLift_norm hd, hweight]
  exact generated_yes_budget N hN

/-- Every full coefficient solution on a NO input has norm at least N. -/
theorem no_full_norm (N : Nat) {r t d : Nat} (hd : 0 < d)
    (S : Fin t → Fin r → Int) (hno : No N S)
    (y : Fin r → Fin d → Int)
    (hrows : ∀ j k, rowEval S (fun i => y i k) j = oneCoeffs d k) :
    (N : Int) ≤ vectorNormSq y := by
  apply le_trans (hno (fun i => y i ⟨0, hd⟩) ?_) (slice_norm_le y ⟨0, hd⟩)
  intro j
  simpa [oneCoeffs] using hrows j ⟨0, hd⟩

theorem generated_no_core (N : Nat) (hN : 16 ≤ N) {r t d : Nat}
    (hd : 0 < d) (S : Fin t → Fin r → Int) (hno : No N S)
    (y : Fin r → Fin d → Int) :
    ¬ CoefficientCoreRelation (generatedSourceParameters N hN).radius
      (generatedSourceParameters N hN).scale S y := by
  intro hy
  have hnorm := no_full_norm N hd S hno y hy.1
  have hmul := mul_le_mul_of_nonneg_left hnorm
    (show (0 : Int) ≤ 1 + ((generatedSourceParameters N hN).scale : Int) ^ 2 by positivity)
  have hgap := generated_no_budget N hN
  linarith [hy.2]

theorem generated_yes_sourceVerifier (N : Nat) (hN : 16 ≤ N) {r t d : Nat}
    (hd : 0 < d) (S : Fin t → Fin r → Int) (hyes : Yes N S) :
    let p := generatedSourceParameters N hN
    ∃ u : BinaryWord (SourceEncoding.bitLength r d p.radius),
      SourceEncoding.sourceVerifier p.radius p.scale S u = true := by
  obtain ⟨c, _, hc⟩ := generated_yes_core N hN hd S hyes
  exact ⟨SourceEncoding.encode _ (constantLift d c),
    SourceEncoding.sourceVerifier_complete _ _ _ _ hc⟩

theorem generated_no_sourceVerifier (N : Nat) (hN : 16 ≤ N) {r t d : Nat}
    (hd : 0 < d) (S : Fin t → Fin r → Int) (hno : No N S)
    (u : BinaryWord (SourceEncoding.bitLength r d (generatedSourceParameters N hN).radius)) :
    SourceEncoding.sourceVerifier (generatedSourceParameters N hN).radius
      (generatedSourceParameters N hN).scale S u = false := by
  apply Bool.eq_false_iff.mpr
  intro hu
  exact generated_no_core N hN hd S hno _
    (SourceEncoding.sourceVerifier_sound _ _ _ _ hu)

theorem generated_yes_finalSourceCheck (N : Nat) (hN : 16 ≤ N) {r t d z : Nat}
    (hd : 0 < d) (S : Fin t → Fin r → Int) (hyes : Yes N S) :
    ∃ c : Fin r → Int, BinaryVector c ∧
      finalSourceCheck (z := z) (generatedSourceParameters N hN) S (constantLift d c) = true := by
  obtain ⟨c, hbin, hc⟩ := generated_yes_core N hN hd S hyes
  exact ⟨c, hbin, finalSourceCheck_complete _ _ _ hc⟩

theorem generated_no_finalSourceCheck (N : Nat) (hN : 16 ≤ N) {r t d z : Nat}
    (hd : 0 < d) (S : Fin t → Fin r → Int) (hno : No N S)
    (hr : r ≤ 512 * N ^ 2) (hS : BinaryMatrix S) (y : Fin r → Fin d → Int) :
    finalSourceCheck (z := z) (generatedSourceParameters N hN) S y = false := by
  apply Bool.eq_false_iff.mpr
  intro hy
  exact generated_no_core N hN hd S hno y
    (generated_finalSourceCheck_sound N hN S y hr hS hy)

end NuSeal.SourcePromise
