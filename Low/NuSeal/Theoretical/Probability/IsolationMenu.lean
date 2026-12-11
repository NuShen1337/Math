import Theoretical.Probability.IsolationMoments
import MathlibImports

/-!
The original fixed-length isolation menu: `j = 1, ..., L_iso`, where
`L_iso = nextpow2 (ell + 1)`. The good index is a proof-only choice from the
unknown solution-set cardinality, never a value the algorithm must compute.
-/
namespace NuSeal

/-- The least power of two not below `a`, as in the original source. -/
def nextPowerOfTwo (a : ℕ) : ℕ := 2 ^ Nat.clog 2 a

theorem nextPowerOfTwo_pos (a : ℕ) : 0 < nextPowerOfTwo a := by
  exact Nat.pow_pos (by decide)

theorem le_nextPowerOfTwo (a : ℕ) : a ≤ nextPowerOfTwo a :=
  Nat.le_pow_clog (by decide) a

/-- Minimality certifies that this is the original `nextpow2` rule. -/
theorem nextPowerOfTwo_le_pow_iff (a e : ℕ) :
    nextPowerOfTwo a ≤ 2 ^ e ↔ a ≤ 2 ^ e := by
  unfold nextPowerOfTwo
  rw [Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  exact Nat.clog_le_iff_le_pow (by decide : 1 < 2)

/-- Original isolation menu length, with no removed or padded-away bad slots. -/
def isolationMenuLength (ell : ℕ) : ℕ := nextPowerOfTwo (ell + 1)

theorem isolationMenuLength_pos (ell : ℕ) : 0 < isolationMenuLength ell :=
  nextPowerOfTwo_pos _

theorem length_add_one_le_isolationMenuLength (ell : ℕ) :
    ell + 1 ≤ isolationMenuLength ell := le_nextPowerOfTwo _

/-- The source choice `ceil(log₂ s) + 1`; `Nat.clog` is the exact ceiling log. -/
def isolationGoodIndex (s : ℕ) : ℕ := Nat.clog 2 s + 1

theorem isolationGoodIndex_pos (s : ℕ) : 0 < isolationGoodIndex s := by
  simp [isolationGoodIndex]

/-- Every possible nonempty solution-set size has its good index in the
original menu. The cardinality bound follows later from binary word length. -/
theorem isolationGoodIndex_le_menu (ell s : ℕ) (hs : s ≤ 2 ^ ell) :
    isolationGoodIndex s ≤ isolationMenuLength ell := by
  have hk := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hs
  have hm := length_add_one_le_isolationMenuLength ell
  unfold isolationGoodIndex
  omega

/-- Strict upper bracket for the ceiling power, including the edge case s=1. -/
theorem pow_clog_lt_twice (s : ℕ) (hs : 0 < s) : 2 ^ Nat.clog 2 s < 2 * s := by
  by_cases hone : s = 1
  · subst s
    norm_num [Nat.clog_one_right]
  · have hs1 : 1 < s := by omega
    have hk : 0 < Nat.clog 2 s := Nat.clog_pos (by decide) hs1
    have hlo := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hs1
    have he : Nat.clog 2 s = (Nat.clog 2 s).pred + 1 := (Nat.succ_pred_eq_of_pos hk).symm
    calc
      2 ^ Nat.clog 2 s = 2 ^ (Nat.clog 2 s).pred * 2 := by
        conv_lhs => rw [he]
        rw [pow_succ]
      _ < 2 * s := by omega

/-- The exact source mean lies in `(1/4,1/2]`, with no asymptotic relaxation. -/
theorem isolationGoodIndex_mean_interval (s : ℕ) (hs : 0 < s) :
    (1 / 4 : ℝ) < (s : ℝ) * (1 / 2 : ℝ) ^ isolationGoodIndex s ∧
      (s : ℝ) * (1 / 2 : ℝ) ^ isolationGoodIndex s ≤ 1 / 2 := by
  have hupper : (s : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 s := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) s)
  have hlower : (2 : ℝ) ^ Nat.clog 2 s < 2 * (s : ℝ) := by
    exact_mod_cast (pow_clog_lt_twice s hs)
  have hden : 0 < 2 * (2 : ℝ) ^ Nat.clog 2 s := by positivity
  have heq : (s : ℝ) * (1 / 2 : ℝ) ^ isolationGoodIndex s =
      (s : ℝ) / (2 * (2 : ℝ) ^ Nat.clog 2 s) := by
    rw [isolationGoodIndex, pow_succ, one_div_pow]
    ring
  rw [heq]
  constructor
  · apply (lt_div_iff₀ hden).2
    nlinarith
  · apply (div_le_iff₀ hden).2
    nlinarith

/-- Binary input length gives the exact cardinality budget needed by the menu. -/
theorem binary_solution_card_le (ell : ℕ) (W : Finset (BinaryWord ell)) :
    W.card ≤ 2 ^ ell := by
  simpa only [card_binaryWord] using W.card_le_univ

/-- The isolation menu is inhabited even when the input word length is zero. -/
instance isolationMenuLength_neZero (ell : ℕ) : NeZero (isolationMenuLength ell) :=
  ⟨Nat.ne_of_gt (isolationMenuLength_pos ell)⟩

/-- One-based source menu value, represented by a zero-based `Fin` slot. -/
def isolationMenuIndex {ell : ℕ} (i : Fin (isolationMenuLength ell)) : ℕ := i.val + 1

theorem isolationMenuIndex_pos {ell : ℕ} (i : Fin (isolationMenuLength ell)) :
    0 < isolationMenuIndex i := by simp [isolationMenuIndex]

theorem isolationMenuIndex_le {ell : ℕ} (i : Fin (isolationMenuLength ell)) :
    isolationMenuIndex i ≤ isolationMenuLength ell := by
  exact Nat.succ_le_of_lt i.isLt

/-- The original full experiment: independently uniform one-based menu slot,
matrix with `L_iso` rows, and `L_iso` offset bits. Every tape has one fixed size. -/
noncomputable def isolationLaw (ell : ℕ) :
    FiniteRealLaw (Fin (isolationMenuLength ell) ×
      AffineHashTape ell (isolationMenuLength ell)) :=
  (FiniteRealLaw.uniform (Fin (isolationMenuLength ell))).joint
    (fun _ => FiniteRealLaw.uniform (AffineHashTape ell (isolationMenuLength ell)))

/-- The retained count in the complete menu-and-tape experiment. -/
noncomputable def isolationCount {ell : ℕ} (W : Finset (BinaryWord ell))
    (out : Fin (isolationMenuLength ell) × AffineHashTape ell (isolationMenuLength ell)) : ℕ :=
  affineRetainedCount W (isolationMenuIndex out.1) (isolationMenuIndex_le out.1) out.2

/-- Existence of a proof-only good slot. Neither the menu sampler nor the
retention test is given this slot or the unknown solution-set cardinality. -/
def isolationGoodSlot {ell : ℕ} (W : Finset (BinaryWord ell)) :
    Fin (isolationMenuLength ell) :=
  ⟨Nat.clog 2 W.card,
    Nat.lt_of_succ_le (isolationGoodIndex_le_menu ell W.card (binary_solution_card_le ell W))⟩

theorem isolationGoodSlot_index {ell : ℕ} (W : Finset (BinaryWord ell)) :
    isolationMenuIndex (isolationGoodSlot W) = isolationGoodIndex W.card := rfl

/-- The original P10 bound for an actual nonempty finite solution set,
derived from uniform affine matrix-and-offset sampling. No one-point,
pairwise-independence, moment, good-slot, or menu-membership premise remains. -/
theorem affine_isolation_probability {ell : ℕ} (W : Finset (BinaryWord ell))
    (hW : W.Nonempty) :
    (3 : ℝ) / (16 * (isolationMenuLength ell : ℝ)) ≤
      (isolationLaw ell).prob (fun out => isolationCount W out = 1) := by
  have hs : 0 < W.card := Finset.card_pos.mpr hW
  have hm := isolationGoodIndex_mean_interval W.card hs
  have h := FiniteRealLaw.uniform_menu_isolation_probability
    (I := Fin (isolationMenuLength ell))
    (fun _ => FiniteRealLaw.uniform (AffineHashTape ell (isolationMenuLength ell)))
    (fun i t => affineRetainedCount W (isolationMenuIndex i) (isolationMenuIndex_le i) t)
    (isolationGoodSlot W)
    ((W.card : ℝ) * (1 / 2 : ℝ) ^ isolationGoodIndex W.card)
    (le_of_lt hm.1) hm.2
    (affineRetainedCount_expect W (isolationMenuIndex (isolationGoodSlot W))
      (isolationMenuIndex_le (isolationGoodSlot W)))
    (affineRetainedCount_factorial_le_mean_sq W (isolationMenuIndex (isolationGoodSlot W))
      (isolationMenuIndex_le (isolationGoodSlot W)))
  simpa only [Fintype.card_fin, isolationLaw, isolationCount] using h

end NuSeal
