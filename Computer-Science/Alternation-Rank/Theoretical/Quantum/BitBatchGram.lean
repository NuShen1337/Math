import Theoretical.Quantum.ResponseHadamard
import Theoretical.Quantum.PhaseGram

open scoped BigOperators

namespace NPOracle.PhaseGram

open QuantumQuery

variable {a m : Nat}

def padCuts (cuts : List (ThresholdPhase a)) (m : Nat) : List (ThresholdPhase a) :=
  cuts ++ List.replicate (m - cuts.length) (0, false)

theorem pad_cuts_length (cuts : List (ThresholdPhase a)) (h : cuts.length ≤ m) :
    (padCuts cuts m).length = m := by
  simp [padCuts]
  omega

theorem pad_cuts_word (cuts : List (ThresholdPhase a)) (m : Nat) (i : Fin (a + 1)) :
    batchPhaseWord (padCuts cuts m) i = batchPhaseWord cuts i := by
  simp only [padCuts, batchPhaseWord, List.foldr_append]
  have hd (k : Nat) : batchPhaseWord (List.replicate k ((0, false) : ThresholdPhase a)) i = false := by
    induction k with
    | zero => rfl
    | succ k ih => simpa only [batchPhaseWord, List.replicate_succ, List.foldr_cons,
        thresholdPhase, Bool.false_and, Bool.false_xor] using ih
  rw [show (List.replicate (m - cuts.length) ((0, false) : ThresholdPhase a)).foldr
    (fun cut acc => Bool.xor (thresholdPhase cut i) acc) false = false from hd _]

/-- The addressed slot of a batch padded with inactive response eigenbits. -/
def paddedCut (cuts : List (ThresholdPhase a)) (h : cuts.length ≤ m) (j : Fin m) : ThresholdPhase a :=
  (padCuts cuts m)[j.val]'(by rw [pad_cuts_length cuts h]; exact j.isLt)

theorem padded_cuts_code (cuts : List (ThresholdPhase a)) (h : cuts.length ≤ m) :
    List.ofFn (paddedCut cuts h) = padCuts cuts m := by
  apply List.ext_getElem (by simp [pad_cuts_length cuts h])
  intro j hj _
  simp [paddedCut]

section Encoding

variable {A R B : Type}

private noncomputable def programmedState (address : B → A) (response : B → R)
    (x : EuclideanSpace ℂ B) : EuclideanSpace ℂ (A × R × B) := by
  classical
  exact WithLp.toLp 2 fun z => if z.1 = address z.2.2 ∧ z.2.1 = response z.2.2 then x z.2.2 else 0

private theorem programmedState_inner [Fintype A] [Fintype R] [Fintype B]
    (address : B → A) (response : B → R) (x y : EuclideanSpace ℂ B) :
    inner ℂ (programmedState address response x) (programmedState address response y) = inner ℂ x y := by
  classical
  let f (u : A) (v : R) (b : B) :=
    if u = address b ∧ v = response b then inner ℂ (x b) (y b) else 0
  have hf (u : A) (v : R) (b : B) : inner ℂ (programmedState address response x (u, v, b))
      (programmedState address response y (u, v, b)) = f u v b := by
    by_cases h : u = address b ∧ v = response b <;> simp [programmedState, f, h]
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, hf]
  calc
    _ = ∑ v, ∑ b, ∑ u, f u v b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = ∑ b, ∑ v, ∑ u, f u v b := Finset.sum_comm
    _ = _ := by simp [f, ite_and]

end Encoding

/-- A batch of bit queries yields exactly the Gram matrices of legal phase
words. Conversely, the address and character tuple of each word can be kept
with its work label and prepared by the inverse response-register transform. -/
theorem bit_batch_gram_iff_phase (G : Fin (a + 1) → Fin (a + 1) → ℂ) :
    BitBatchGram m G ↔ PureBatchGram m G := by
  classical
  constructor
  · rintro ⟨B, finite, batch, ψ, hnorm, hG⟩
    let _ : Fintype B := finite
    obtain ⟨U, hU⟩ := batch.response_conjugacy
    refine ⟨B, finite, batch.thresholdCuts, U ψ, fun b => (batch.thresholdCuts_length b).le,
      (U.norm_map ψ).trans hnorm, ?_⟩
    intro i j
    rw [← funext (batch.responsePhase_threshold i), ← funext (batch.responsePhase_threshold j),
      ← hU, ← hU, U.inner_map_map, hG]
  · rintro ⟨B, finite, cuts, ψ, hwidth, hnorm, hG⟩
    let _ : Fintype B := finite
    let basis := BatchBasis (Fin (a + 2)) B m
    let batch : Batch (Fin (a + 2)) basis m :=
      { Label := Fin (a + 2), Work := B, layout := Equiv.refl _, key := id }
    let code (b : B) := paddedCut (cuts b) (hwidth b)
    let address (b : B) (j : Fin m) := (code b j).1
    let response (b : B) (j : Fin m) := (code b j).2
    let encode := programmedState address response
    have hcode (b : B) : List.ofFn (code b) = padCuts (cuts b) m := padded_cuts_code _ _
    have hp (i : Fin (a + 1)) (x : EuclideanSpace ℂ B) :
        phaseState (batch.responsePhase (thresholdAnswer i)) (encode x) =
          encode (phaseState (fun b => batchPhaseWord (cuts b) i) x) := by
      apply PiLp.ext
      rintro ⟨u, v, b⟩
      by_cases h : u = address b ∧ v = response b
      · have hword : batch.responsePhase (thresholdAnswer i) (u, v, b) =
            batchPhaseWord (cuts b) i := by
          rw [batch.responsePhase_threshold]
          change batchPhaseWord (List.ofFn fun j => (u j, v j)) i = _
          rw [h.1, h.2]
          change batchPhaseWord (List.ofFn (code b)) i = _
          rw [hcode, pad_cuts_word]
        change (if batch.responsePhase (thresholdAnswer i) (u, v, b) then -(encode x (u, v, b))
          else encode x (u, v, b)) = _
        rw [hword]
        simp [phaseState, encode, programmedState, h]
      · simp [phaseState, encode, programmedState, h]
    obtain ⟨U, hU⟩ := batch.response_conjugacy
    refine ⟨basis, inferInstance, batch, U.symm (encode ψ), ?_, ?_⟩
    · have he := congrArg Complex.re (programmedState_inner address response ψ ψ)
      change RCLike.re (inner ℂ (encode ψ) (encode ψ)) = RCLike.re (inner ℂ ψ ψ) at he
      rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq, hnorm, one_pow] at he
      rw [U.symm.norm_map]
      nlinarith only [he, norm_nonneg (encode ψ)]
    · intro i j
      rw [← U.inner_map_map, hU, hU, U.apply_symm_apply, hp, hp, programmedState_inner, hG]

/-- The legal-word convex hull is the single-batch Gram set for bit queries. -/
theorem bit_batch_gram_iff (G : Fin (a + 1) → Fin (a + 1) → ℂ) :
    BitBatchGram m G ↔
      ∃ weight : LegalWord a m → ℝ,
        (∀ w, 0 ≤ weight w) ∧ (∑ w, weight w) = 1 ∧ G = convexGram weight := by
  rw [bit_batch_gram_iff_phase, pure_batch_gram_iff]

end NPOracle.PhaseGram
