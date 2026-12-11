import Theoretical.Rank.RankCircuitModel
import Paper.CertificateVerifier
import Mathlib.Tactic.Ring

namespace NPOracle

namespace BoolFormula

variable {α β : Type}

@[simp] theorem eval_rename (p : BoolFormula α) (f : α → β) (x : β → Bool) :
    (p.rename f).eval x = p.eval (x ∘ f) := by
  induction p <;> simp [rename, eval, *]

@[simp] theorem size_rename (p : BoolFormula α) (f : α → β) :
    (p.rename f).size = p.size := by
  induction p <;> simp [rename, size, *]

@[simp] theorem eval_all (xs : List (BoolFormula α)) (x : α → Bool) :
    (all xs).eval x = xs.all (eval x) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    change (eval x y && (all ys).eval x) = (eval x y && ys.all (eval x))
    rw [ih]

theorem size_all_le (xs : List (BoolFormula α)) (budget : Nat)
    (h : ∀ p ∈ xs, p.size ≤ budget) : (all xs).size ≤ 1 + xs.length * (budget + 1) := by
  induction xs with
  | nil => simp [all, size]
  | cons p xs ih =>
    have hp := h p List.mem_cons_self
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change 1 + p.size + (all xs).size ≤ 1 + (xs.length + 1) * (budget + 1)
    rw [Nat.succ_mul]
    omega

end BoolFormula

namespace RankCircuit

open BoolFormula
variable {n k : Nat}

private theorem local_eval (G : CertificateVerifier.Signs n) (s t : Fin (k + 1)) (i : Fin n)
    (v : Fin (k + 1) → Transcript n) :
    (localFormula G s t i).eval (fun ij => v ij.1 ij.2) =
      CertificateVerifier.localTest G i (history (v s) i) (history (v t) i) := by
  simp only [localFormula, eval_all, List.all_map, Function.comp_def]
  rfl

private theorem pair_eval (G : CertificateVerifier.Signs n) (s t : Fin (k + 1))
    (v : Fin (k + 1) → Transcript n) :
    (pairFormula G s t).eval (fun ij => v ij.1 ij.2) = CertificateVerifier.pairTest G (v s) (v t) := by
  simp only [pairFormula, CertificateVerifier.pairTest, eval_all, List.all_map, Function.comp_def,
    BoolFormula.implies, CertificateVerifier.implies, eval, local_eval]

theorem verifier_eval (G : CertificateVerifier.Signs n) (out legal : BoolFormula (Fin n))
    (v : Fin (k + 1) → Transcript n) :
    (verifier G out legal).eval (fun ij => v ij.1 ij.2) =
      CertificateVerifier.check G (fun b => out.eval b) (fun b => legal.eval b) v := by
  simp only [verifier, priorChecks, CertificateVerifier.check, eval, eval_all, List.all_map, Function.comp_def,
    eval_rename, BoolFormula.implies, CertificateVerifier.implies, pair_eval]

private theorem local_size (G : CertificateVerifier.Signs n) (s t : Fin (k + 1)) (i : Fin n) :
    (localFormula G s t i).size ≤ 1 + 16 * n := by
  unfold localFormula
  refine (size_all_le _ 15 ?_).trans ?_
  · intro p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    exact Nat.le_refl 15
  · rw [List.length_map, List.length_finRange]
    have := i.isLt
    omega

private theorem pair_size (G : CertificateVerifier.Signs n) (s t : Fin (k + 1)) :
    (pairFormula G s t).size ≤ 1 + n * (8 + 16 * n) := by
  unfold pairFormula
  refine (size_all_le _ (7 + 16 * n) ?_).trans ?_
  · intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    have hu := local_size G s t i
    simp only [BoolFormula.implies, size]
    omega
  · rw [List.length_map, List.length_finRange, show 7 + 16 * n + 1 = 8 + 16 * n by omega]

/-- A circuit with an explicit size bound checks all witnesses for the
binary-threshold verifier, including the ordered pair tests. -/
theorem verifier_size (G : CertificateVerifier.Signs n) (out legal : BoolFormula (Fin n)) :
    (verifier (k := k) G out legal).size ≤ verifierSizeBound n k out.size legal.size := by
  let m := k + 1
  have hzero : (all ((List.finRange n).map (fun i : Fin n => .neg (.input ((0 : Fin m), i))))).size ≤
      1 + 3 * n := by
    refine (size_all_le _ 2 ?_).trans ?_
    · intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      exact Nat.le_refl 2
    · simp only [List.length_map, List.length_finRange]
      omega
  have hflip : (all ((List.finRange k).map (fun i =>
      .xor (out.rename (i.castSucc, ·)) (out.rename (i.succ, ·))))).size ≤ 1 + k * (2 + 2 * out.size) := by
    refine (size_all_le _ (1 + 2 * out.size) ?_).trans ?_
    · intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      simp only [size, size_rename]
      omega
    · rw [List.length_map, List.length_finRange, show 1 + 2 * out.size + 1 = 2 + 2 * out.size by omega]
  have hpairs (i : Fin m) :
      (priorChecks G i).size ≤ 1 + m * (5 + n * (8 + 16 * n)) := by
    unfold priorChecks
    refine (size_all_le _ (4 + n * (8 + 16 * n)) ?_).trans ?_
    · intro p hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      have hh := pair_size G i j
      simp only [size, BoolFormula.implies]
      omega
    · rw [List.length_map, List.length_finRange,
        show 4 + n * (8 + 16 * n) + 1 = 5 + n * (8 + 16 * n) by omega]
  have hlegal : (all ((List.finRange m).map fun i =>
      .conj (legal.rename (i, ·)) (priorChecks G i))).size ≤
        1 + m * (3 + legal.size + m * (5 + n * (8 + 16 * n))) := by
    refine (size_all_le _ (2 + legal.size + m * (5 + n * (8 + 16 * n))) ?_).trans ?_
    · intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      have hh := hpairs i
      simp only [size, size_rename]
      omega
    · rw [List.length_map, List.length_finRange,
        show 2 + legal.size + m * (5 + n * (8 + 16 * n)) + 1 =
          3 + legal.size + m * (5 + n * (8 + 16 * n)) by omega]
  simp only [verifier, size, verifierSizeBound]
  change 1 + (1 + _ + _) + _ ≤ 5 + 3 * n + k * (2 + 2 * out.size) +
    m * (3 + legal.size + m * (5 + n * (8 + 16 * n)))
  dsimp only [m] at *
  omega

theorem verifier_satisfiable (G : CertificateVerifier.Signs n) (F : System n)
    (hF : Respects G.graph F) (out legal : BoolFormula (Fin n))
    (hc : ∀ x, legal.eval x = true ↔ Certified F x) :
    (∃ cert : CertificateWire n k → Bool, (verifier G out legal).eval cert = true) ↔
      RankAtLeast G.graph (fun x => out.eval x) F k := by
  rw [← CertificateVerifier.executable_threshold G _ F hF _ hc]
  constructor
  · rintro ⟨cert, h⟩
    refine ⟨fun i j => cert (i, j), ?_⟩
    rw [← verifier_eval]
    exact h
  · rintro ⟨cert, h⟩
    exact ⟨fun ij => cert ij.1 ij.2, (verifier_eval _ _ _ cert).trans h⟩

theorem binary_threshold_resource (G : CertificateVerifier.Signs n) (F : System n)
    (hF : Respects G.graph F) (out legal : BoolFormula (Fin n))
    (hc : ∀ x, legal.eval x = true ↔ Certified F x) :
    (RankAtLeast G.graph (fun x => out.eval x) F k →
      k < 2 ^ n ∧ ∃ cert : CertificateWire n k → Bool, (verifier G out legal).eval cert = true) ∧
    (k < 2 ^ n →
      Fintype.card (CertificateWire n k) ≤ n * 2 ^ n ∧
      (verifier (k := k) G out legal).size ≤ 2 ^ (2 * n) *
        (16 * n ^ 2 + 11 * n + 15 + 2 * out.size + legal.size)) := by
  constructor
  · intro h
    exact ⟨rank_bound hF h, (verifier_satisfiable G F hF out legal hc).mpr h⟩
  · intro hk
    let m := k + 1
    have hm : m ≤ 2 ^ n := hk
    have hsq : m ^ 2 ≤ 2 ^ (2 * n) := by
      rw [Nat.mul_comm 2 n, pow_mul]
      exact Nat.pow_le_pow_left hm _
    have hle : m ≤ m ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h1 : 1 ≤ m ^ 2 := (Nat.succ_pos k).trans_le hle
    have hk' : k ≤ m ^ 2 := (Nat.le_succ _).trans hle
    constructor
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm n]
      exact Nat.mul_le_mul_right _ hm
    · apply (verifier_size G out legal).trans
      have hp : verifierSizeBound n k out.size legal.size ≤
          m ^ 2 * (16 * n ^ 2 + 11 * n + 15 + 2 * out.size + legal.size) := by
        calc
          _ = 1 * (5 + 3 * n) + k * (2 + 2 * out.size) +
                m * (3 + legal.size) + m ^ 2 * (5 + n * (8 + 16 * n)) := by
            simp only [verifierSizeBound, ← show m = k + 1 from rfl]
            ring
          _ ≤ m ^ 2 * (5 + 3 * n) + m ^ 2 * (2 + 2 * out.size) +
                m ^ 2 * (3 + legal.size) + m ^ 2 * (5 + n * (8 + 16 * n)) :=
            Nat.add_le_add
              (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ hk'))
                (Nat.mul_le_mul_right _ hle)) (Nat.le_refl _)
          _ = _ := by ring
      exact hp.trans (Nat.mul_le_mul_right _ hsq)

end RankCircuit

end NPOracle
