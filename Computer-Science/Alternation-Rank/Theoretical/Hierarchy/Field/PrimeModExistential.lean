import Theoretical.Hierarchy.Field.PrimeModExistentialModel
import Theoretical.Hierarchy.Field.PrimeModReadout
import Theoretical.Hierarchy.Advice.ParityIsolationSuccess

namespace NPOracle.PrimeModReadout

open ParityIsolation TodaExistential

private theorem count_to_sum {A : Type} [Fintype A] (P : A → Prop) :
    eventCount A P = ∑ x : A, indicator (P x) (1 : Nat) := by
  classical
  unfold eventCount indicator
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem tensor_count {outer k : Nat} {W : Type} [Fintype W] (verify : Transcript outer → W → Bool) (tape : Tape outer k) :
    eventCount (Transcript outer × W) (fun w => tensorVerify verify tape w = true) =
      ∑ x : Transcript outer, if hashValue tape (assignmentVector x) = 0 then eventCount W (fun w => verify x w = true) else 0 := by
  classical
  rw [count_to_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : hashValue tape (assignmentVector x) = 0
  · simp only [tensorVerify, h, ite_true, ← count_to_sum]
  · simp [tensorVerify, h, indicator]

private theorem term_zero {p outer k : Nat} {W : Type} [Fintype W] (verify : Transcript outer → W → Bool)
    (tape : Tape outer k) (x : Transcript outer) (h : ¬(hashValue tape (assignmentVector x) = 0 ∧
      FixedModCounting.nonzeroMod p (verify x) = true)) :
    (if hashValue tape (assignmentVector x) = 0 then eventCount W (fun w => verify x w = true) else 0) % p = 0 := by
  by_cases hv : hashValue tape (assignmentVector x) = 0
  · have hm : eventCount W (fun w => verify x w = true) % p = 0 := by
      by_contra hm
      have yes : FixedModCounting.nonzeroMod p (verify x) = true := bne_iff_ne.mpr hm
      exact h ⟨hv, yes⟩
    simp only [hv, ite_true, hm]
  · simp [hv]

private theorem singleton_mod_yes {p outer k : Nat} {W : Type} [Fintype W] (verify : Transcript outer → W → Bool)
    (tape : Tape outer k) (x : Transcript outer) (hx : hashValue tape (assignmentVector x) = 0 ∧
      FixedModCounting.nonzeroMod p (verify x) = true)
    (unique : ∀ y, hashValue tape (assignmentVector y) = 0 ∧ FixedModCounting.nonzeroMod p (verify y) = true → y = x) :
    FixedModCounting.nonzeroMod p (tensorVerify verify tape) = true := by
  classical
  rw [FixedModCounting.nonzeroMod, tensor_count, Finset.sum_nat_mod]
  have ht (y : Transcript outer) :
      (if hashValue tape (assignmentVector y) = 0 then eventCount W (fun w => verify y w = true) else 0) % p =
        if y = x then eventCount W (fun w => verify x w = true) % p else 0 := by
    by_cases hy : y = x
    · subst y
      simp [hx.1]
    · rw [ite_eq_right hy]
      exact term_zero verify tape y (fun h => hy (unique y h))
  have hm := hx.2
  simp only [FixedModCounting.nonzeroMod] at hm
  simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Nat.mod_mod, hm]

private theorem empty_mod_no {p outer k : Nat} {W : Type} [Fintype W] (verify : Transcript outer → W → Bool)
    (tape : Tape outer k) (hno : ∀ x, FixedModCounting.nonzeroMod p (verify x) = false) :
    FixedModCounting.nonzeroMod p (tensorVerify verify tape) = false := by
  classical
  rw [FixedModCounting.nonzeroMod, tensor_count, Finset.sum_nat_mod]
  have ht (x : Transcript outer) :
      (if hashValue tape (assignmentVector x) = 0 then eventCount W (fun w => verify x w = true) else 0) % p = 0 :=
    term_zero verify tape x (fun h => Bool.noConfusion ((hno x).symm.trans h.2))
  simp [ht]

private theorem field_bool_roundtrip (v : ZMod 2) : fieldBit (boolBit v) = v := by
  have each (i : Fin 2) : fieldBit (boolBit ((ZMod.finEquiv 2) i)) = (ZMod.finEquiv 2) i := by fin_cases i <;> decide
  simpa only [RingEquiv.apply_symm_apply] using each ((ZMod.finEquiv 2).symm v)

private theorem bool_field_roundtrip (b : Bool) : boolBit (fieldBit b) = b := by cases b <;> decide

private noncomputable def acceptedVectors {p outer : Nat} {W : Type} [Fintype W] (verify : Transcript outer → W → Bool) :
    Finset (Vector outer) :=
  Finset.univ.filter (fun v => FixedModCounting.nonzeroMod p (verify (fun i => boolBit (v i))) = true)

private theorem mem_accepted {p outer k : Nat} {W : Type} [Fintype W] (verify : Transcript outer → W → Bool)
    (tape : Tape outer k) (x : Transcript outer) :
    assignmentVector x ∈ survivors (acceptedVectors (p := p) verify) tape ↔
      hashValue tape (assignmentVector x) = 0 ∧ FixedModCounting.nonzeroMod p (verify x) = true := by
  have h : (fun i => boolBit (assignmentVector x i)) = x := funext fun i => bool_field_roundtrip (x i)
  simp only [acceptedVectors, survivors, Finset.mem_filter, Finset.mem_univ, true_and, h, and_comm]

private theorem output_exists {p outer : Nat} [Fact p.Prime] {W : Type} [Fintype W] (verify : Transcript outer → W → Bool)
    (tape : BatchTape outer) : FixedModCounting.nonzeroMod p (modExistentialVerifier (p := p) verify tape) = true ↔
      ∃ j k, FixedModCounting.nonzeroMod p (tensorVerify verify (tape j k)) = true := by
  have slot (j : Fin 9) (k : Fin (outer + 3)) : isolateVerify verify tape (finProdFinEquiv (j, k)) = tensorVerify verify (tape j k) := by
    unfold isolateVerify
    simp only [Equiv.symm_apply_apply]
    rw [show (finProdFinEquiv.symm (finProdFinEquiv (j, k))).2 = k from
      congrArg Prod.snd ((finProdFinEquiv (m := 9) (n := outer + 3)).symm_apply_apply (j, k))]
  rw [modExistentialVerifier, flat_prime_readout]
  simp only [List.any_eq_true, List.mem_ofFn, id_eq]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    obtain ⟨⟨j, k⟩, rfl⟩ := (finProdFinEquiv (m := 9) (n := outer + 3)).surjective i
    refine ⟨j, k, ?_⟩
    simpa only [slot] using hi
  · rintro ⟨j, k, hk⟩
    refine ⟨_, ⟨finProdFinEquiv (j, k), rfl⟩, ?_⟩
    simpa only [slot] using hk

/-- Mod-p existential isolation over an arbitrary finite inner witness
type. The returned Boolean verifier uses one nonnegative count; its
nonzero residue has the same error bounds as binary isolation. -/
theorem prime_mod_existential_lifting {p outer : Nat} [Fact p.Prime] {W : Type} [Fintype W]
    (verify : Transcript outer → W → Bool) :
    ((∃ x, FixedModCounting.nonzeroMod p (verify x) = true) →
      3 * eventCount (BatchTape outer) (fun tape => FixedModCounting.nonzeroMod p (modExistentialVerifier (p := p) verify tape) = false) ≤
        Fintype.card (BatchTape outer)) ∧
    ((∀ x, FixedModCounting.nonzeroMod p (verify x) = false) → ∀ tape : BatchTape outer,
      FixedModCounting.nonzeroMod p (modExistentialVerifier (p := p) verify tape) = false) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    let V := acceptedVectors (p := p) verify
    have hxV : assignmentVector x ∈ V := by
      have h : (fun i => boolBit (assignmentVector x i)) = x := funext fun i => bool_field_roundtrip (x i)
      simp only [V, acceptedVectors, Finset.mem_filter, Finset.mem_univ, true_and, h, hx]
    have hgood := fixed_batch_isolates_singleton V ⟨_, hxV⟩
    refine (Nat.mul_le_mul_left 3 (eventCount_mono ?_)).trans hgood
    rintro tape hno ⟨j, k, honly⟩
    obtain ⟨winner, hw⟩ := Finset.card_eq_one.mp honly
    let candidate (i : Fin outer) := boolBit (winner i)
    have hvec : assignmentVector candidate = winner := funext fun i => field_bool_roundtrip (winner i)
    have hy : assignmentVector candidate ∈ survivors V (tape j k) := by rw [hvec, hw]; exact Finset.mem_singleton_self _
    have yes := singleton_mod_yes verify (tape j k) candidate ((mem_accepted verify _ _).mp hy) (fun y hy => by
      have hm := (mem_accepted verify (tape j k) y).mpr hy
      change assignmentVector y ∈ survivors V (tape j k) at hm
      rw [hw, Finset.mem_singleton] at hm
      funext i
      exact (bool_field_roundtrip (y i)).symm.trans (congrArg (fun f : Vector outer => boolBit (f i)) hm))
    have h := (output_exists verify tape).mpr ⟨j, k, yes⟩
    rw [h] at hno
    cases hno
  · intro hno tape
    rw [← Bool.not_eq_true, output_exists]
    rintro ⟨j, k, hj⟩
    rw [empty_mod_no verify (tape j k) hno] at hj
    cases hj

end NPOracle.PrimeModReadout
