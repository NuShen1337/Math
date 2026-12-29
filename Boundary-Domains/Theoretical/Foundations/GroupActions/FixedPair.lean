import Theoretical.Foundations.GroupActions.CentralSplit

/-! # Separating the common fixed space from the two root-group averages -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

variable {X Y : Type} [Group X] [Group Y]

variable {ρ : G →* Sq d} {i : X →* G} {j : Y →* G} {c : Y → X →* G}

theorem angle_scalar {p x y z : ℝ} (hp : 46080^2 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : p*z^2 ≤ x*y) : z ≤ (x+y)/92160 := by
  have hm := (mul_le_mul_of_nonneg_right hp (sq_nonneg z)).trans hz
  nlinarith [sq_nonneg (x-y)]

variable [Fintype G] [Fintype X] [Fintype Y]

theorem iterated_average {A : Sq d} (h : Isometric ρ) (i : X →* G) (ha : A.IsHermitian) :
    Invariant (ρ.comp i) (average (ρ.comp i) A - average ρ A) ∧
    PerpFixed ρ (average (ρ.comp i) A - average ρ A) ∧
    trSquare (average (ρ.comp i) A - average ρ A) ≤ trSquare A := by
  have hf := (average_invariant ρ A).comp i
  refine ⟨(average_invariant _ _).sub hf,?_,?_⟩
  · have he := (average_orthogonal h A).average h i
    rw [average_sub,average_fixed hf] at he
    exact he
  · have hh := average_le (h.comp i) (ha.sub (average_hermitian ρ ha))
    rw [average_sub,average_fixed hf] at hh
    exact hh.trans (average_complement h ha)

theorem common_part {A B : Sq d} (h : Isometric ρ) (i : X →* G) (j : Y →* G)
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    tprod (average (ρ.comp i) A) (average (ρ.comp j) B) ≤
      trSquare (average ρ (A+B))/4 +
        tprod (average (ρ.comp i) A-average ρ A) (average (ρ.comp j) B-average ρ B) := by
  have hu := (iterated_average h i ha).2.1 _ (average_invariant ρ B)
  have hv := (iterated_average h j hb).2.1 _ (average_invariant ρ A)
  rw [tprod_sub,tprod_comm (average ρ B),tprod_comm (average ρ B)] at hu
  rw [tprod_sub] at hv
  have hd := trSquare_nonneg ((average_hermitian ρ ha).sub (average_hermitian ρ hb))
  rw [trSquare_sub] at hd
  rw [average_add,trSquare_add,tprod_sub_left,tprod_sub,tprod_sub]
  linarith

theorem CentralPair.fixed_inner (hc : CentralPair i j c) (h : Isometric ρ)
    {p m : ℕ} (hp : Nat.Prime p) (hn : Fintype.card Y = p^m) (hbnd : 46080^2 ≤ p)
    {A B : Sq d} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    tprod (average (ρ.comp i) A) (average (ρ.comp j) B) ≤
      trSquare (average ρ (A+B))/4 + (trSquare A + trSquare B)/92160 := by
  obtain ⟨hi,ho,hx⟩ := iterated_average h i ha
  obtain ⟨hj,_,hy⟩ := iterated_average h j hb
  have hu := (average_hermitian (ρ.comp i) ha).sub (average_hermitian ρ ha)
  have hv := (average_hermitian (ρ.comp j) hb).sub (average_hermitian ρ hb)
  have ht := hc.angle h hp hn hu hv hi hj ho
  have hp' : (46080:ℝ)^2 ≤ (p:ℝ) := by exact_mod_cast hbnd
  have hz := angle_scalar hp' (trSquare_nonneg hu) (trSquare_nonneg hv) ht
  exact (common_part h i j ha hb).trans (add_le_add le_rfl (hz.trans (by linarith)))

theorem average_close (h : Isometric ρ) {A : Sq d} {r : ℝ}
    (hr : 0 ≤ r) (hb : ∀ g, trSquare (A-pull (ρ g) A) ≤ r) :
    trSquare (A-average ρ A) ≤ r := by
  have he (g : G) : trSquare A - r/2 ≤ tprod A (pull (ρ g) A) := by
    have hh : trSquare (pull (ρ g) A) = trSquare A := congrArg Complex.re (pull_pair h g A A)
    have hg := hb g
    rw [trSquare_sub,hh] at hg
    linarith
  have hs := sum_le_sum (s := univ) (fun g _ => he g)
  rw [Finset.sum_const,card_univ,nsmul_eq_mul,mul_comm] at hs
  have hm := (le_div_iff₀ (show 0 < (Fintype.card G : ℝ) by positivity)).mpr hs
  have hx : trSquare (average ρ A) = tprod A (average ρ A) := by
    rw [tprod_comm]
    exact (average_square h A).symm
  rw [average_deficit h,hx,average_expand]
  linarith

theorem CentralPair.near_inner (hc : CentralPair i j c) (h : Isometric ρ)
    {p m : ℕ} (hp : Nat.Prime p) (hn : Fintype.card Y = p^m) (hbnd : 46080^2 ≤ p)
    {A B : Sq d} (ha : A.IsHermitian) (hb : B.IsHermitian) {δ : ℝ} (hd : 0 ≤ δ)
    (hi : ∀ x, trSquare (A - pull (ρ (i x)) A) ≤ 16*δ)
    (hj : ∀ y, trSquare (B - pull (ρ (j y)) B) ≤ 16*δ) :
    tprod A B ≤ trSquare (average ρ (A+B))/4 + (trSquare A + trSquare B)/92160 +
      4*Real.sqrt δ*(Real.sqrt (trSquare A)+Real.sqrt (trSquare B)) := by
  have hu := average_hermitian (ρ.comp i) ha
  have hv := average_hermitian (ρ.comp j) hb
  have hx := average_close (A := A) (h.comp i) (by positivity : 0 ≤ 16*δ) hi
  have hy := average_close (A := B) (h.comp j) (by positivity : 0 ≤ 16*δ) hj
  have hs : Real.sqrt (16*δ) = 4*Real.sqrt δ := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16),show Real.sqrt 16 = 4 by rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]]
  have h1 := (trace_le_root (ha.sub hu) hb).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx) (Real.sqrt_nonneg _))
  have h2 := (trace_le_root hu (hb.sub hv)).trans
    (mul_le_mul (Real.sqrt_le_sqrt (average_le (h.comp i) ha))
      (Real.sqrt_le_sqrt hy) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [tprod_sub_left,hs] at h1
  rw [tprod_sub,hs] at h2
  linarith [hc.fixed_inner h hp hn hbnd ha hb]

end BoundaryDomains.Forms
