import Theoretical.Hierarchy.H2.H2SamplerRandom
import Theoretical.WeakList.WeakListShift

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Hadamard

open WeakList BatchAdvice BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  AdaptiveSATBlocks Polynomial LocalCert

noncomputable section

variable {w d t k : Nat}

abbrev Row (w : Nat) := Bool × Bool × Transcript w
abbrev Plan (w t : Nat) := Fin t → Row w

def vote (f : Transcript w → Bool) (r : Row w) (j : Fin w) : Bool :=
  r.1 && (f (flipBit r.2.2 j) ^^ r.2.1)

def read (f : Transcript w → Bool) (v : Plan w t) : Transcript w :=
  fun j => decide (countBits (fun i => (v i).1) < 2 * countBits (fun i => vote f (v i) j))

private def pad {U : Type} (e : U ↪ Fin t) (v : U → Row w) : Plan w t :=
  Function.extend e v (fun _ => (false, false, fun _ => false))

private theorem pad_count {U : Type} [Fintype U] (e : U ↪ Fin t) (v : U → Row w)
    (f : Row w → Bool) (off : f (false, false, fun _ => false) = false) :
    countBits (fun i => f (pad e v i)) = (Finset.univ.filter fun i => f (v i) = true).card := by
  rw [countBits, List.sum_ofFn, ← Finset.card_filter]
  symm
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [pad, e.injective.extend_apply]
    exact (Finset.mem_filter.mp hi).2
  · exact fun _ _ _ _ h => e.injective h
  · intro j hj
    have p := (Finset.mem_filter.mp hj).2
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      rw [pad, e.injective.extend_apply] at p
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p⟩, rfl⟩
    simp [pad, Function.extend, h, off] at p

private def grid (e : Finset (Fin d) ↪ Fin t) (v : Fin d → Transcript w)
    (b : Transcript d) : Plan w t :=
  pad e (fun S => (decide S.Nonempty, S.fold xor false b, subsetXor v S))

private theorem read_grid (e : Finset (Fin d) ↪ Fin t) (v : Fin d → Transcript w)
    (b : Transcript d) (f : Transcript w → Bool) :
    read f (grid e v b) =
      glCandidateList (fun S j => f (flipBit (subsetXor v S) j)) b := by
  funext j
  unfold read grid glCandidateList glPredictBit
  rw [pad_count _ _ (fun r => r.1) rfl, pad_count _ _ (fun r => vote f r j) rfl]
  simp only [vote, Bool.and_eq_true, decide_eq_true_eq, Finset.filter_filter]

private def embed {U : Type} [Fintype U] (le : Fintype.card U ≤ t) : U ↪ Fin t :=
  (Fintype.equivFin U).toEmbedding.trans (Fin.castLEEmb le)

/-- The predictor has advantage at least 1/(2p) on uniform parity
masks. The same target string is used for every mask. -/
def bias (p : Nat) (f : Transcript w → Bool) (x : Transcript w) : Prop :=
  1 / (p : ℝ) * Fintype.card (Transcript w) ≤
    ∑ r : Transcript w, boolSign (f r ^^ boolInner r x)

def size (w p : Nat) := 2 * (8 * w * p^2 + 1)

private theorem dimension (w p : Nat) (hp : 0 < p) :
    ∃ d : Nat, 2^d ≤ size w p ∧
      8 * (w : ℝ) ≤ (1 / (p : ℝ)) ^ 2 * ((2 ^ d - 1 : Nat) : ℝ) := by
  let R := 8 * w * p^2 + 1
  let d := Nat.log 2 R + 1
  have hi : 2^d ≤ 2 * R := by
    rw [show d = Nat.log 2 R + 1 from rfl, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.succ_ne_zero _))
  have lo : R < 2^d := Nat.lt_pow_succ_log_self (by decide) _
  have n : 8 * w * p^2 ≤ 2^d - 1 := by unfold R at lo; omega
  refine ⟨d, hi, ?_⟩
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  exact_mod_cast n

/-- A common set of polynomially many plans covers every correlated
pair in a finite family. No assignment bits are supplied to the plans. -/
theorem simultaneous {I : Type} [Fintype I] (f : I → Transcript w → Bool)
    (x : I → Transcript w) {p : Nat} (hp : 0 < p) (small : Fintype.card I < 2^k) :
    ∃ table : Fin (k * size w p) → Plan w (size w p),
      ∀ i, bias p (f i) (x i) → ∃ j, read (f i) (table j) = x i := by
  classical
  obtain ⟨d, fit, lower⟩ := dimension w p hp
  let e : Finset (Fin d) ↪ Fin (size w p) :=
    embed (by simpa [Fintype.card_finset] using fit)
  let u : Transcript d ↪ Fin (size w p) :=
    embed (by simpa [Transcript] using fit)
  let Ω := (Fin d → Transcript w) × (Finset (Fin d) → Unit)
  let bad (i : I) (ω : Ω) := bias p (f i) (x i) ∧
    ∀ b, read (f i) (grid e ω.1 b) ≠ x i
  have half (i) : 2 * eventCount Ω (bad i) ≤ Fintype.card Ω := by
    by_cases h : bias p (f i) (x i)
    · have good : 1 / (p : ℝ) * Fintype.card (Transcript w × Unit) ≤
          ∑ r : Transcript w × Unit, boolSign (f i r.1 ^^ boolInner r.1 (x i)) := by
        simpa [Fintype.sum_prod_type, bias] using h
      have recov := goldreich_levin_list_hit (fun r (_ : Unit) => f i r) (x i)
        (1 / (p : ℝ)) (by positivity) good lower
      refine (Nat.mul_le_mul_right _ (by decide : 2 ≤ 8)).trans ((Nat.mul_le_mul_left _
        (eventCount_mono ?_)).trans recov)
      intro ω miss b eq
      exact miss.2 b ((read_grid e _ b _).trans eq)
    simp [bad, h, eventCount]
  obtain ⟨tapes, ok⟩ := OracleDecision.fixed_tapes_avoid k small bad half
  let plans := fun j : Fin k => Function.extend u (grid e (tapes j).1)
    (fun _ => fun _ => (false, false, fun _ => false))
  refine ⟨fun j => plans (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2, ?_⟩
  intro i h
  obtain ⟨j, hj⟩ := ok i
  obtain ⟨b, hb⟩ := not_forall_not.mp (fun fail => hj ⟨h, fail⟩)
  refine ⟨finProdFinEquiv (j, u b), ?_⟩
  simp only [Equiv.symm_apply_apply, plans, u.injective.extend_apply]
  exact hb

theorem bias_iff {p : Nat} (hp : 0 < p) (f : Transcript w → Bool) (x : Transcript w) :
    bias p f x ↔ (p + 1) * Fintype.card (Transcript w) ≤
      2 * p * eventCount _ (fun r => f r = boolInner r x) := by
  classical
  have eq (r : Transcript w) : boolSign (f r ^^ boolInner r x) =
      2 * (if f r = boolInner r x then (1 : ℝ) else 0) - 1 := by
    cases f r <;> cases boolInner r x <;> norm_num [boolSign]
  have cast : (eventCount _ (fun r => f r = boolInner r x) : ℝ) =
      ∑ r : Transcript w, if f r = boolInner r x then (1 : ℝ) else 0 := by
    rw [eventCount, Finset.card_filter]
    simp
  unfold bias
  simp only [eq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← cast, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  constructor <;> intro h <;> linarith

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Hadamard
