import Theoretical.Hierarchy.Toda.TodaPrefixCoins
import Theoretical.Hierarchy.Toda.TodaQuantifierStep

namespace NPOracle.TodaExistential.Quantifiers

open ParityIsolation

private theorem next_width_monotone {n n' w w' : Nat} (hn : n ≤ n') (hw : w ≤ w') : nextWidth n w ≤ nextWidth n' w' := by
  rw [next_width_exact, next_width_exact]
  gcongr

private theorem universal_width_eq (n w : Nat) : universalWidth n w = nextWidth n (w + 2) + 2 := by
  simp [universalWidth, StaticParity.arity_eq]

def witnessBudget (largest : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => universalWidth largest (witnessBudget largest d)

def coinBudget (largest : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => (2 * rounds largest) * coinBudget largest d + 18 * (largest + 3) * (largest + 2) * (largest + 1)

theorem witness_width_at_depth (qs : Quantifiers) (largest : Nat) (h : maxWidth qs ≤ largest) :
    witnessWidth qs ≤ witnessBudget largest (depth qs) := by
  induction qs with
  | done => rfl
  | existsBits n rest ih =>
    have hn : n ≤ largest := (le_max_left _ _).trans h
    have hr : maxWidth rest ≤ largest := (le_max_right _ _).trans h
    change nextWidth n (witnessWidth rest) ≤ witnessBudget largest (1 + depth rest)
    rw [Nat.add_comm 1, witnessBudget, universal_width_eq]
    exact (next_width_monotone hn ((ih hr).trans (Nat.le_add_right _ _))).trans (Nat.le_add_right _ _)
  | forallBits n rest ih =>
    have hn : n ≤ largest := (le_max_left _ _).trans h
    have hr : maxWidth rest ≤ largest := (le_max_right _ _).trans h
    change universalWidth n (witnessWidth rest) ≤ witnessBudget largest (1 + depth rest)
    rw [Nat.add_comm 1, witnessBudget, universal_width_eq, universal_width_eq]
    exact Nat.add_le_add_right (next_width_monotone hn (Nat.add_le_add_right (ih hr) _)) _

private theorem coin_step_count (n : Nat) (rest : Quantifiers) :
    Fintype.card ((Fin (2 * rounds n) × CoinPosition rest) ⊕ (Bool × Coin n)) =
      2 * rounds n * Fintype.card (CoinPosition rest) + 2 * Fintype.card (Coin n) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

private theorem coin_step_bound {n largest b : Nat} (h : n ≤ largest) :
    2 * rounds n * b + 2 * Fintype.card (Coin n) ≤
      2 * rounds largest * b + 18 * (largest + 3) * (largest + 2) * (largest + 1) := by
  have hround : rounds n ≤ rounds largest := by unfold rounds; omega
  apply Nat.add_le_add ((Nat.mul_le_mul_right b) (Nat.mul_le_mul_left 2 hround))
  calc
    _ ≤ 2 * (9 * (n + 3) * (n + 2) * (n + 1)) := Nat.mul_le_mul_left 2 (isolation_fair_coin_bound n)
    _ = 18 * (n + 3) * (n + 2) * (n + 1) := by ring
    _ ≤ _ := by gcongr

theorem coin_width_at_depth (qs : Quantifiers) (largest : Nat) (h : maxWidth qs ≤ largest) :
    Fintype.card (CoinPosition qs) ≤ coinBudget largest (depth qs) := by
  induction qs with
  | done => exact (Fintype.card_empty).le
  | existsBits n rest ih | forallBits n rest ih =>
    have hn : n ≤ largest := (le_max_left _ _).trans h
    have hr : maxWidth rest ≤ largest := (le_max_right _ _).trans h
    change Fintype.card ((Fin (2 * rounds n) × CoinPosition rest) ⊕ (Bool × Coin n)) ≤ coinBudget largest (1 + depth rest)
    rw [coin_step_count, Nat.add_comm 1, coinBudget]
    exact (coin_step_bound hn).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (ih hr)) _)

/-- At each fixed prefix depth, both finite resources are bounded by
natural-coefficient polynomials of the maximal quantified width. -/
theorem fixed_depth_resource_polynomials (d : Nat) :
    ∃ (witness coin : Polynomial Nat), ∀ (qs : Quantifiers) (largest : Nat), depth qs = d → maxWidth qs ≤ largest →
      witnessWidth qs ≤ witness.eval largest ∧ Fintype.card (CoinPosition qs) ≤ coin.eval largest := by
  have hpoly (t : Nat) : ∃ (w c : Polynomial Nat), ∀ n, witnessBudget n t = w.eval n ∧ coinBudget n t = c.eval n := by
    induction t with
    | zero => exact ⟨0, 0, fun _ => by simp [witnessBudget, coinBudget]⟩
    | succ t ih =>
      obtain ⟨w, c, ht⟩ := ih
      let X : Polynomial Nat := Polynomial.X
      refine ⟨2 * (9 * (X + 3) * (X + 16 * (X + 4) * (w + 4) + 2) + 2) + 2,
        16 * (X + 4) * c + 18 * (X + 3) * (X + 2) * (X + 1), fun n => ?_⟩
      obtain ⟨hw, hc⟩ := ht n
      simp only [witnessBudget, coinBudget, universal_width_eq, next_width_exact, hw, hc, rounds,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one, X, Polynomial.eval_X]
      constructor <;> ring
  obtain ⟨w, c, hp⟩ := hpoly d
  refine ⟨w, c, fun qs biggest hd hle => ?_⟩
  obtain ⟨hw, hc⟩ := hp biggest
  exact ⟨(witness_width_at_depth qs biggest hle).trans_eq (hd.symm ▸ hw),
    (coin_width_at_depth qs biggest hle).trans_eq (hd.symm ▸ hc)⟩

end NPOracle.TodaExistential.Quantifiers
