import Theoretical.Probability.ModuloSamplerActual
import Theoretical.Encryption.InnerMatrixSchemeNoise

set_option backward.isDefEq.respectTransparency false

/-! # Exact cumulative-table counting for the actual noise sampler -/
namespace NuSeal.ModuloSampler
open scoped BigOperators
open FiniteRealLaw InnerMatrixScheme

/-- Each integer table weight counts exactly that many full table ranks. -/
theorem sum_tableSelect (entries : List Nat) (f : Nat → ℝ) :
    (∑ r : Fin entries.sum, f (tableSelect entries r.val)) =
      ∑ j : Fin entries.length, (entries.get j : ℝ) * f j.val := by
  induction entries generalizing f with
  | nil => simp
  | cons a rest ih =>
    simp only [List.sum_cons, List.length_cons]
    rw [Fin.sum_univ_add, Fin.sum_univ_succ]
    have hlo : ∀ r : Fin a, tableSelect (a :: rest) (r.castAdd rest.sum).val = 0 := by
      intro r
      simp only [tableSelect, Fin.val_castAdd, r.isLt, ↓reduceIte]
    have hhi : ∀ r : Fin rest.sum,
        tableSelect (a :: rest) (r.natAdd a).val = 1 + tableSelect rest r.val := by
      intro r
      simp only [tableSelect, Fin.val_natAdd]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    simp_rw [hlo, hhi]
    rw [ih (fun j => f (1 + j))]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fin.val_zero, List.get_cons_zero, Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp [Nat.add_comm]

theorem sum_tableSelect_ofFn {n : Nat} (weights : Fin n → Nat) (g : Nat → ℝ) :
    (∑ r : Fin (List.ofFn weights).sum, g (tableSelect (List.ofFn weights) r.val)) =
      ∑ j : Fin n, (weights j : ℝ) * g j.val := by
  rw [sum_tableSelect]
  let e : Fin (List.ofFn weights).length ≃ Fin n := finCongr List.length_ofFn
  apply Fintype.sum_equiv e
  intro j
  have he : (List.ofFn weights).get j = weights (e j) := List.get_ofFn weights j
  rw [he]
  rfl

/-- Cumulative-table rank decoding, with all ranks in its normalized interval. -/
def tableRankMap (c : Config) (r : Fin (tableTotal c)) : Fin c.tableEntries :=
  ⟨tableSelect (tableList c) r.val, by
    have h := tableSelect_lt (tableList c) r.val r.isLt
    simpa only [tableList, List.length_ofFn] using h⟩

noncomputable def uniformTableLaw (c : Config) : FiniteRealLaw (Fin c.tableEntries) := by
  letI : NeZero (tableTotal c) := ⟨Nat.ne_of_gt (tableTotal_pos c)⟩
  exact (uniform (Fin (tableTotal c))).map (tableRankMap c)

theorem uniformTableLaw_expect (c : Config) (f : Fin c.tableEntries → ℝ) :
    (uniformTableLaw c).expect f =
      (∑ j, (tableWeight c j : ℝ) * f j) / tableTotal c := by
  let : NeZero (tableTotal c) := ⟨Nat.ne_of_gt (tableTotal_pos c)⟩
  rw [uniformTableLaw, expect_map]
  unfold expect
  simp only [uniform, Fintype.card_fin, ← Finset.mul_sum]
  have hf : ∃ g : Nat → ℝ, ∀ j : Fin c.tableEntries, g j.val = f j := by
    refine ⟨fun j => if h : j < c.tableEntries then f ⟨j,h⟩ else 0, ?_⟩
    intro j
    simp [j.isLt]
  obtain ⟨g, hg⟩ := hf
  have hsum := sum_tableSelect_ofFn (tableWeight c) g
  have hleft : (∑ r : Fin (tableTotal c), f (tableRankMap c r)) =
      ∑ r : Fin (tableList c).sum, g (tableSelect (tableList c) r.val) := by
    apply Finset.sum_congr rfl
    intro r _
    exact (hg (tableRankMap c r)).symm
  rw [hleft]
  unfold tableList
  rw [hsum]
  simp_rw [hg]
  rw [div_eq_mul_inv, mul_comm]


theorem uniformTableLaw_weight (c : Config) (j : Fin c.tableEntries) :
    (uniformTableLaw c).weight j = (tableWeight c j : ℝ) / tableTotal c := by
  classical
  have h := uniformTableLaw_expect c (fun i => if i = j then 1 else 0)
  simpa [expect] using h

/-- Exact factorization of the executable noise-index sampler through its
actual bits-to-integer map, modulo operation, and cumulative table. -/
theorem noiseIndexLaw_eq (c : Config) :
    noiseIndexLaw c =
      letI : NeZero (tableTotal c) := ⟨Nat.ne_of_gt (tableTotal_pos c)⟩
      (moduloLaw (2 ^ c.noiseWidth) (tableTotal c)).map (tableRankMap c) := by
  let : NeZero (tableTotal c) := ⟨Nat.ne_of_gt (tableTotal_pos c)⟩
  rw [← uniform_bits_modulo, map_map]
  rfl

theorem noiseIndexLaw_modulo_bound (c : Config) :
    totalVariation (noiseIndexLaw c) (uniformTableLaw c) ≤
      (tableTotal c : ℝ) / (4 * (2 ^ c.noiseWidth : Nat)) := by
  let : NeZero (tableTotal c) := ⟨Nat.ne_of_gt (tableTotal_pos c)⟩
  rw [noiseIndexLaw_eq, uniformTableLaw]
  exact moduloLaw_map_totalVariation_le _ _ _

theorem tableTotal_lt_two_pow_bitLength (c : Config) :
    tableTotal c < 2 ^ ((tableTotal c).log2 + 1) := by
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by decide) _

/-- The original noise tape has exactly 8n extra bits beyond bitlength(total). -/
theorem noiseIndexLaw_slack_bound (c : Config) :
    totalVariation (noiseIndexLaw c) (uniformTableLaw c) ≤
      ((2 : ℝ) ^ (8 * c.n + 2))⁻¹ := by
  let : NeZero (tableTotal c) := ⟨Nat.ne_of_gt (tableTotal_pos c)⟩
  rw [noiseIndexLaw_eq, uniformTableLaw]
  apply (totalVariation_map_le _ _ (tableRankMap c)).trans
  have h := moduloLaw_slack_bound (tableTotal c) ((tableTotal c).log2 + 1) (4 * c.n)
    (Nat.le_of_lt (tableTotal_lt_two_pow_bitLength c))
  simpa only [Config.noiseWidth, show 2 * (4 * c.n) = 8 * c.n by omega] using h

end NuSeal.ModuloSampler
