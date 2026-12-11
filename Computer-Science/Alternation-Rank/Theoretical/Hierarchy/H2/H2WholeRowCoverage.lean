import Theoretical.Hierarchy.H2.H2WholeRow

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

namespace Family

open Empirical

variable {Z : Type} {s : Z → List Bool} {m N : Z → Nat}

variable (A : PolynomialSATBatchDecision) {n : Nat}


private theorem target {Ω : Type} [Fintype Ω] {q : Nat} (V : Ω × Fin q → Prop) (t : Nat) :
    ∃ a : Fin (t * q + 1), near V t a.val ∧ ∀ r : Fin t → Ω, ¬ low V r → a.val ≤ Empirical.score V r := by
  classical
  have bound : eventCount _ V ≤ Fintype.card Ω * q := by
    simpa only [eventCount, Fintype.card_prod, Fintype.card_fin] using
      (Finset.card_le_univ _ : eventCount _ V ≤ Fintype.card (Ω × Fin q))
  have stop : near V t (t * q) := by
    unfold near
    refine (Nat.mul_le_mul_left (20 * t) bound).trans ?_
    exact (le_of_eq (by ring : 20 * t * (Fintype.card Ω * q) =
      20 * (t * q) * Fintype.card Ω)).trans (Nat.le_add_right _ _)
  have ex : ∃ w, near V t w := ⟨_, stop⟩
  exact ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex stop)⟩, Nat.find_spec ex,
    fun r hr => Nat.find_min' ex (near_of_not_low V r hr)⟩

private theorem two_bad {Ω : Type} [Fintype Ω] (S L E : Ω → Prop)
    (cover : ∀ x, ¬ L x → ¬ E x → S x)
    (small : 6 * eventCount _ L ≤ Fintype.card Ω)
    (rare : 6 * eventCount _ E ≤ Fintype.card Ω) :
    2 * Fintype.card Ω ≤ 3 * eventCount _ S := by
  classical
  have bound : Fintype.card Ω ≤ eventCount _ S + eventCount _ L + eventCount _ E := by
    simp only [eventCount, Finset.card_filter, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Ω, (1 : Nat) := by simp
      _ ≤ _ := by
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hL : L z
        · simp [hL]; omega
        by_cases hE : E z
        · simp [hE]
        simp [hL, hE, cover z hL hE]
  omega

private theorem win_count {d q : Nat} (p : Fin d → Transcript q → Bool)
    (v : Fin d → Transcript q) (g : Bool) :
    correctCount p v g + repetitionErrors (fun i => p i (v i) ≠ g) (fun i : Fin d => i) = d := by
  classical
  rw [correctCount, eventCount, Finset.card_filter, repetitionErrors, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin d, (1 : Nat) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : p i (v i) = g <;> simp [indicator, h]
    _ = _ := by simp

private theorem support (r : Tapes A n) (t : Tag A n)
    (count : t.val ≤ Empirical.score (satisfiable A) r)
    (win : ¬ trials A n ≤ 2 * repetitionErrors (fun u =>
      prediction A n (fun _ => true) u (honest A (fun _ => true) u) ≠
        wordCircuitParity (List.ofFn (fun _ : Fin n => true))) r) : supported A t r := by
  let x : Transcript n := fun _ => true
  let g := wordCircuitParity (List.ofFn x)
  let q := fun i j => paddedCircuit (width A (limit n)) (occurrence A n x (r i) j)
  let f := fun i => prediction A n x (r i)
  let v := fun i => honest A x (r i)
  have yes : yesCount v = Empirical.score (satisfiable A) r := by
    rw [yesCount, eventCount_pair]
    simp only [v, honest, circuit_sat_bit_true, Empirical.score, satisfiable, valid, x]
  have wins : trials A n < 2 * correctCount f v g := by
    have eq := win_count f v g
    change ¬ trials A n ≤ 2 * repetitionErrors (fun i => f i (v i) ≠ g)
      (fun i : Fin (trials A n) => i) at win
    omega
  obtain ⟨y, ok⟩ := (check_sat_certificate_iff q f t.val g v).mpr
    ⟨fun _ _ h => h, count.trans_eq yes.symm, wins⟩
  exact ⟨g, ⟨v, y⟩, ok⟩

/-- At least two thirds of the actual rows have a valid certificate
at one threshold within one tenth of a slot per sample of the mean. -/
theorem supported_near (acc : Accurate A) (hn : 1 ≤ n) :
    ∃ t : Tag A n, near (satisfiable (n := n) A) (trials A n) t.val ∧
      2 * Fintype.card (Tapes A n) ≤ 3 * eventCount _ (supported A t) := by
  let x : Transcript n := fun _ => true
  let V := satisfiable (n := n) A
  let bad := fun u => prediction A n x u (honest A x u) ≠ wordCircuitParity (List.ofFn x)
  obtain ⟨t, ht, eq⟩ := target V (trials A n)
  refine ⟨t, ht, two_bad _ (low V) (fun r => trials A n ≤ 2 * repetitionErrors bad r)
    (fun r hl he => support A r t (eq r hl) he) ?_ ?_⟩
  · have le : 6 ≤ 2 ^ (n + 2) :=
      (by decide : 6 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.mul_le_mul_right _ le).trans (tails n (positions_trials_pos A n).1 V).2
  · have le : 6 ≤ 3 * 2 ^ n := Nat.mul_le_mul_left 3
      (show 2 ^ 1 ≤ 2 ^ n from Nat.pow_le_pow_right (by decide) hn)
    have h := honest_error A acc x
    exact (Nat.mul_le_mul_right _ le).trans
      (tail A bad ((Nat.mul_le_mul_right _ (by decide : 3 ≤ 100)).trans h) n)

variable (P : Polynomial Nat) (M : Generator)

private theorem prefix_program :
    ∃ R : Generator, ∀ w r, R.generate (frame w r) = M.generate w := by
  let s := fun z : List Bool × List Bool => frame z.1 z.2
  have first := (read_frame (w := Prod.fst) (r := Prod.snd) (Writes.input s)).1
  obtain ⟨R, spec⟩ := first.map (show Computes M.generate from ⟨M, rfl⟩)
  exact ⟨R, fun w r => spec (w, r)⟩

/-- A successful certificate remains valid after replacing its assignment
table by any solver that supplies a witness at each satisfiable slot. -/
private theorem recertify {t : Tag A n} {r : Tapes A n} (ok : supported A t r)
    (z : Fin (trials A n) → Fin (positions A n) → Assignment A n)
    (all : ∀ i k, satisfiable A (r i, k) → valid A (r i, k) (z i k)) :
    ∃ g m, check A n (fun _ => true) (r, t) g (m, z) = true := by
  obtain ⟨g, ⟨m, y⟩, pass⟩ := ok
  refine ⟨g, m, ?_⟩
  simp only [check, checkSATCertificates, Bool.and_eq_true, decide_eq_true_eq] at pass ⊢
  refine ⟨⟨?_, pass.1.2⟩, pass.2⟩
  have active := pass.1.1
  simp only [List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    id_eq, Bool.or_eq_true, Bool.not_eq_true'] at active ⊢
  intro j
  rcases active j with no | yes
  · exact Or.inl no
  · exact Or.inr (all _ _ ⟨_, yes⟩)

theorem joint_exact_of_program (exact : (ofProgram A P M).Exact) :
    ∃ R : Generator, ∀ n, ∃ a : Transcript (P.eval n), ∀ (t : Tag A n) (r : Tapes A n),
      supported A t r → jointPass A P R a t r := by
  obtain ⟨R, hR⟩ := prefix_program M
  refine ⟨R, fun n => ?_⟩
  obtain ⟨a, ha⟩ := exact n
  refine ⟨a, fun t r h => recertify A h _ fun i k sat => ?_⟩
  have eq : jointAssignment A P R a r i k =
      (ofProgram A P M).propose (fun _ => true) (r i) k a := by
    refine Eq.trans ?_ (program_reference A P M a (r i) k).symm
    simp only [jointAssignment, jointInput, hR]
    rfl
  rw [eq]
  exact ha (fun _ => true) (r i) k sat

/-- Only one high, near-mean threshold needs to work at each length.
Count successes relative to those rows which have some valid certificate. -/
def jointRate (n p : Nat) :=
  ∃ (t : Tag A n) (a : Transcript (P.eval n)),
    near (satisfiable (n := n) A) (trials A n) t.val ∧
      2 * Fintype.card (Tapes A n) ≤ 3 * eventCount _ (supported A t) ∧
      eventCount _ (supported A t) ≤ p * eventCount _ (jointPass A P M a t)

theorem joint_to_row {p : Nat} (h : jointRate A P M n p) :
    (ofRowProgram A P M).rowSuccess n (3 * p) := by
  obtain ⟨t, a, ht, high, freq⟩ := h
  apply jointSuccess A P M (a := a) ht
  rw [mul_assoc]
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (high.trans (Nat.mul_le_mul_left _ freq))

end Family
end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

namespace NPOracle.H2Closure

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch TodaExistential.Timed
  BinaryResidue BitOracleCount
open PaddedBatch PaddedBatch.Uniform PaddedBatch.Uniform.Search

/-- Even a machine reading the full row and allowed to see the actual
query at every slot would yield deterministic polynomial advice. -/
theorem whole_row_iff (A : PolynomialSATBatchDecision) (acc : Accurate A) :
    (∃ (P : Polynomial Nat) (M : Generator) (Q : Polynomial Nat) (cut : Nat),
      ∀ n, cut ≤ n → Family.jointRate A P M n (Q.eval n)) ↔
        DeterministicAdvice parityLanguage := by
  constructor
  · rintro ⟨P, M, Q, cut, ok⟩
    apply advice_of_row_success (Family.ofRowProgram A P M) acc (C 3 * Q) cut
    intro n hn
    rw [eval_mul, eval_C]
    exact Family.joint_to_row A P M (ok n hn)
  · intro h
    obtain ⟨P, M, exact⟩ := Family.program_of_advice A h
    obtain ⟨R, complete⟩ := Family.joint_exact_of_program A P M exact
    refine ⟨P, R, 1, 1, fun n hn => ?_⟩
    obtain ⟨t, near, high⟩ := Family.supported_near A acc hn
    obtain ⟨a, all⟩ := complete n
    refine ⟨t, a, near, high, ?_⟩
    rw [eval_one, one_mul]
    exact eventCount_mono (all t)

end NPOracle.H2Closure
