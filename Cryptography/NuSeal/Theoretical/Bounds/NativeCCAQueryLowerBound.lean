import Theoretical.CCA2.Source.NativeCCASourceTransport
import Theoretical.CCA2.Implementation.NativeCCAResponseResources

/-! Finite query lower bound for the honest native CCA2 game with seed length N.
The one-coordinate advantage is that of the constructed response circuit. -/
noncomputable section
namespace NuSeal.NativeCCA.SourceTransport
open EncodedOriginalPayload hiding Bits

variable {sg mg N r k fg outerRT outerST keyWidth codeWidth responseWidth a capacity ctx st : Nat}
  (data : EncodedOriginalNativeHonestData.Data sg mg N r k fg codeWidth a capacity)
  (outer : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth)
  (hcorrect : outer.Correct)
  {ImageST ImageResponse : Type*} [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
  (imageOT : CircuitOT r k fg ImageST ImageResponse)
  (source0 : SamplingTwoStage.First (base data outer imageOT) N N
    ((originalPublicWidth data.graph N keyWidth+0)+ctx) st)
  (source1 : SamplingTwoStage.Second (base data outer imageOT) N N
    ((originalPublicWidth data.graph N keyWidth+0)+ctx) st)
  (hN : 16 ≤ N) (ha : a = SourcePaddingCircuit.originalLength N hN)
  (hc : capacity = SourcePaddingCircuit.originalCapacity N hN)

theorem query_lower_bound (hData : data.Correct) :
    let Q := Frontend.publicCalls source0.program + Frontend.publicCalls source1.program
    let D := Frontend.decryptCalls source0.program + Frontend.decryptCalls source1.program
    ∃ j : Fin N, (2:ℝ)^N * (ccaAdvantage data outer hcorrect imageOT source0 source1 hN ha hc -
      2*N*|mean data outer hcorrect imageOT source0 source1 hN ha hc j|) ≤
      (((N+1)*Q + D + N : ℕ) : ℝ) := by
  let : NeZero N := ⟨by omega⟩
  dsimp only
  obtain ⟨j, hj⟩ := cca_to_mean data outer hcorrect imageOT source0 source1 hN ha hc hData
  refine ⟨j, ?_⟩
  let Q := Frontend.publicCalls source0.program + Frontend.publicCalls source1.program
  let D := Frontend.decryptCalls source0.program + Frontend.decryptCalls source1.program
  have he : loss data outer imageOT source0 source1 =
      (((N+1)*Q + D + N : ℕ) : ℝ) / (2:ℝ)^N := by
    change (Q:ℝ)/2^N + ((Q+1:ℕ):ℝ)*N*((2:ℝ)^N)⁻¹ + D*((2:ℝ)^N)⁻¹ = _
    push_cast
    ring
  rw [he] at hj
  rw [mul_comm ((2:ℝ)^N)]
  exact (le_div_iff₀ (by positivity)).mp (sub_le_iff_le_add'.mpr hj)

private theorem numerator_budget (N Q D t h : ℕ) (hq : Q+D ≤ 2^t)
    (room : t+h+Nat.clog 2 (N+1)+2 ≤ N) :
    2^(h+1)*((N+1)*Q+D+N) ≤ 2^N := by
  have hcount : Q+D+1 ≤ 2^(t+1) := by
    have hp : 0 < 2^t := by positivity
    rw [pow_succ]
    omega
  have hnum : (N+1)*Q+D+N ≤ 2^(Nat.clog 2 (N+1))*2^(t+1) := calc
    _ ≤ (N+1)*(Q+D+1) := by nlinarith [Nat.zero_le (N*D)]
    _ ≤ _ := Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) hcount
  calc
    _ ≤ _ := Nat.mul_le_mul_left (2^(h+1)) hnum
    _ = 2^(t+h+Nat.clog 2 (N+1)+2) := by rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) room

/-- Finite size--advantage tradeoff for the actual one-coordinate response.
The query budget can be exponential in t, with a separate advantage exponent h. -/
theorem dyadic_bit_gap (hData : data.Correct) (t h : ℕ)
    (hq : (Frontend.publicCalls source0.program + Frontend.publicCalls source1.program) +
      (Frontend.decryptCalls source0.program + Frontend.decryptCalls source1.program) ≤ 2^t)
    (room : t+h+Nat.clog 2 (N+1)+2 ≤ N)
    (hadv : 1/(2:ℝ)^h ≤ ccaAdvantage data outer hcorrect imageOT source0 source1 hN ha hc) :
    ∃ j : Fin N, 1/(4*N*(2:ℝ)^h) ≤
      |mean data outer hcorrect imageOT source0 source1 hN ha hc j| := by
  let Q := Frontend.publicCalls source0.program + Frontend.publicCalls source1.program
  let D := Frontend.decryptCalls source0.program + Frontend.decryptCalls source1.program
  obtain ⟨j, hj⟩ := query_lower_bound data outer hcorrect imageOT source0 source1 hN ha hc hData
  let v := |mean data outer hcorrect imageOT source0 source1 hN ha hc j|
  let α := ccaAdvantage data outer hcorrect imageOT source0 source1 hN ha hc
  have hloss : (((N+1)*Q + D + N : ℕ) : ℝ) / (2:ℝ)^N ≤ 1/(2:ℝ)^(h+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul, mul_comm]
    exact_mod_cast numerator_budget N Q D t h hq room
  have hg : α-2*N*v ≤ 1/(2:ℝ)^(h+1) := by
    apply le_trans _ hloss
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm (α-2*N*v)]
    exact hj
  change 1/(2:ℝ)^h ≤ α at hadv
  rw [pow_succ, div_mul_eq_div_div] at hg
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  refine ⟨j, ?_⟩
  change 1/(4*(N:ℝ)*2^h) ≤ v
  calc
    _ = (1/(2:ℝ)^h/2)/(2*N) := by ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by linarith)

end NuSeal.NativeCCA.SourceTransport

namespace NuSeal.NativeCCA.ResponseResources
open ClassicalOracleBackend WrapperResources

private noncomputable def indexAt (B : ℕ → ℕ) (m : ℕ) : ℕ := by
  classical
  exact if h : ∃ n, B n = m then Classical.choose h else 0

private theorem indexAt_value {B : ℕ → ℕ} (hinj : Function.Injective B) (N : ℕ) :
    indexAt B (B N) = N := by
  have hit : ∃ n, B n = B N := ⟨N,rfl⟩
  unfold indexAt
  rw [dite_eq_left hit]
  exact hinj (Classical.choose_spec hit)

private theorem reindexed_size {B f : ℕ → ℕ} (hf : ∀ n, f n ≤ B n) :
    PolynomiallyBounded (fun m => f (indexAt B m)) := by
  classical
  refine ⟨⟨f 0+1,1⟩, fun m => ?_⟩
  simp only [Monomial.eval, pow_one]
  unfold indexAt
  split
  · rename_i h
    have hh := (hf (Classical.choose h)).trans_eq (Classical.choose_spec h)
    nlinarith
  · nlinarith

set_option maxHeartbeats 1000000 in
/-- The actual ciphertext-only response grows polynomially in the *charged
input budget*, even when that budget is superpolynomial in the native index. -/
theorem response_cost_in_budget {p c ell t a s : ℕ → ℕ}
    (base : ∀ n, Primitive (p n+1) (c n))
    (first : ∀ n, SamplingTwoStage.First (base n) (ell n) (t n) (p n+a n) (s n))
    (second : ∀ n, SamplingTwoStage.Second (base n) (ell n) (t n) (p n+a n) (s n))
    (j : ∀ n, Fin (ell n)) (B : ℕ → ℕ) (hinj : Function.Injective B)
    (hsize : ∀ n, measuredResource (base n) + ell n + t n + a n + s n +
      (first n).program.constants + (first n).program.gates + (first n).program.calls +
      (second n).program.constants + (second n).program.gates + (second n).program.calls ≤ B n) :
    ∃ q : Monomial, ∀ n, measuredResource (ResponseCircuit.primitive (base n) (first n) (second n) (j n))
      ≤ q.eval (B n) := by
  let i := indexAt B
  have bounded : PolynomiallyBounded (fun m => B (i m)) :=
    reindexed_size (B := B) (f := B) (fun _ => le_rfl)
  have hp : PolynomialFamily (fun m => ResponseCircuit.primitive (base (i m)) (first (i m))
      (second (i m)) (j (i m))) := by
    apply polynomial_family (fun m => base (i m)) (fun m => first (i m)) (fun m => second (i m))
    case hbase =>
      apply polynomiallyBounded_of_le bounded
      intro m
      change measuredResource (base (i m)) ≤ B (i m)
      have hh := hsize (i m)
      omega
    all_goals
      apply polynomiallyBounded_of_le bounded
      intro m
      have hh := hsize (i m)
      omega
  obtain ⟨q,hq⟩ := hp
  refine ⟨q,fun n => ?_⟩
  have hr := hq (B n)
  change measuredResource (ResponseCircuit.primitive (base (i (B n))) (first (i (B n)))
    (second (i (B n))) (j (i (B n)))) ≤ q.eval (B n) at hr
  rw [show i (B n) = n from indexAt_value hinj n] at hr
  exact hr

end NuSeal.NativeCCA.ResponseResources

#print axioms NuSeal.NativeCCA.SourceTransport.query_lower_bound
#print axioms NuSeal.NativeCCA.SourceTransport.dyadic_bit_gap
#print axioms NuSeal.NativeCCA.ResponseResources.response_cost_in_budget
