import Theoretical.Foundations.GroupActions.CentralPair

/-! # The fixed-space estimate on a simultaneous eigenspace of the central averages -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

variable {X Y : Type} [Group X] [Group Y]

variable {ρ : G →* Sq d} {i : X →* G} {j : Y →* G} {c : Y → X →* G}

theorem pull_hermitian (M : Sq d) {A : Sq d} (h : A.IsHermitian) :
    (pull M A).IsHermitian := by
  simp only [IsHermitian,pull,conjTranspose_mul,conjTranspose_conjTranspose,h.eq,Matrix.mul_assoc]

theorem pull_inner (h : Isometric ρ) (g : G) {A : Sq d} (ha : A.IsHermitian) :
    tprod A (pull (ρ g) A) ≤ trSquare A := by
  have he : trSquare (pull (ρ g) A) = trSquare A :=
    congrArg Complex.re (pull_pair h g A A)
  have hs := trSquare_nonneg (ha.sub (pull_hermitian (ρ g) ha))
  rw [trSquare_sub,he] at hs
  linarith

variable [Fintype X]

theorem CentralPair.zero_inner (hc : CentralPair i j c) (h : Isometric ρ)
    {A : Sq d} (hi : Invariant (ρ.comp i) A) {y : Y}
    (hz : average (ρ.comp (c y)) A = 0) :
    tprod A (pull (ρ (j y)) A) = 0 := by
  rw [← tprod_average (h.comp i) hi,hc.average_translate hi,hz]
  simp [pull,tprod]

theorem CentralPair.split_bound [Fintype Y] (hc : CentralPair i j c) (h : Isometric ρ)
    {p m : ℕ} (hp : Nat.Prime p) (hn : Fintype.card Y = p^m)
    {A : Sq d} (ha : A.IsHermitian) (hi : Invariant (ρ.comp i) A) (ho : PerpFixed ρ A)
    (hs : ∀ y, SplitAt ρ c A y) :
    p * trSquare (average (ρ.comp j) A) ≤ trSquare A := by
  classical
  obtain ⟨S,hS⟩ := hc.exceptional ρ A
  have he : trSquare (average (ρ.comp j) A) = tprod A (average (ρ.comp j) A) :=
    (show trSquare (average (ρ.comp j) A) = tprod (average (ρ.comp j) A) A from
      (average_square (h.comp j) A).symm).trans (tprod_comm _ _)
  have ha0 := trSquare_nonneg ha
  rw [he]
  by_cases ht : S = ⊤
  · have hi' := hc.trivial_center hi (fun y => (hS y).mp (by rw [ht]; trivial))
    rw [tprod_comm,ho _ hi',mul_zero]
    exact ha0
  have hf := proper_fraction hp hn ht
  have hh (y : Y) : tprod A (pull (ρ (j y)) A) ≤
      (if y ∈ S then (1:ℝ) else 0)*trSquare A := by
    split
    · rw [one_mul]
      exact pull_inner h _ ha
    · next hnot =>
      have hz : average (ρ.comp (c y)) A = 0 := by
        refine (hs y).resolve_left fun hy => hnot ((hS y).mpr ?_)
        rw [← hy]
        exact average_invariant _ _
      rw [hc.zero_inner h hi hz,zero_mul]
  have hm := sum_le_sum (s := univ) (fun y _ => hh y)
  rw [← Finset.sum_mul,Finset.sum_boole] at hm
  have ht' : (univ.filter fun y => y ∈ S).card = Nat.card S := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun y => y ∈ S)).symm
  rw [ht'] at hm
  rw [average_expand,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hf' : (p:ℝ) * (Nat.card S : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hf
  refine (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg p)).trans ?_
  rw [← mul_assoc,mul_comm (trSquare A)]
  exact mul_le_mul_of_nonneg_right hf' ha0

end BoundaryDomains.Forms
