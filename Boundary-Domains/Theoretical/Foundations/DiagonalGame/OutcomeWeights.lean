import Statement.Foundations.DiagonalGame.EntangledSlots
import Theoretical.Bounds.Compression.Energy

/-! # Total probability for arbitrary finite local measurements -/

noncomputable section
namespace BoundaryDomains.Diagonal

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Bounds
open scoped Matrix

variable {V : Type} [Fintype V] {a b k : ℕ} {P : Table V a}
variable {E : V → V → Prop}

theorem total_left {ι : Type*} [Fintype ι] (R : Block ℂ a b)
    (M : ι → Square a) (hm : ∑ u, (M u)ᴴ * M u = 1) :
    ∑ u, energy (M u * R) = energy R := by
  simp only [energy,pair,conjTranspose_mul,← Matrix.mul_assoc]
  simp_rw [Matrix.mul_assoc Rᴴ (M _)ᴴ (M _)]
  rw [← map_sum,← Matrix.trace_sum,← Matrix.sum_mul,← Matrix.mul_sum,hm,Matrix.mul_one]

theorem transpose_energy (R : Block ℂ a b) : energy Rᵀ = energy R := by
  simp only [energy_entries,transpose_apply]
  exact sum_comm

theorem outcome_total {ι κ : Type*} [Fintype ι] [Fintype κ]
    {R : Block ℂ a b} (hr : R ≠ 0) {M : ι → Square a} {N : κ → Square b}
    (hm : ∑ u, (M u)ᴴ * M u = 1) (hn : ∑ v, (N v)ᴴ * N v = 1) :
    ∑ u, ∑ v, weight R (M u) (N v) = 1 := by
  have he (u : ι) : ∑ v, energy (M u * R * (N v)ᵀ) = energy (M u * R) := by
    conv => lhs; arg 2; ext v; rw [← transpose_energy,transpose_mul,transpose_transpose]
    rw [total_left _ _ hn,transpose_energy]
  simp only [weight,← sum_div,he,total_left _ _ hm]
  exact div_self (mt (energy_zero R).mp hr)

theorem weight_nonneg (R : Block ℂ a b) (M : Square a) (N : Square b) :
    0 ≤ weight R M N :=
  div_nonneg (energy_nonneg _) (energy_nonneg _)

theorem expected_le_one {R : Block ℂ a b} (hr : R ≠ 0)
    {M : Local V k a} {N : Local V k b} (x y : V ⊕ Fin k)
    (hm : ∑ u, (M x u)ᴴ * M x u = 1) (hn : ∑ v, (N y v)ᴴ * N y v = 1) :
    expected E R M N x y ≤ 1 := by
  unfold expected
  split
  · have ht := outcome_total hr hm hn
    rw [Fintype.sum_option] at ht
    refine le_trans ?_ ht.le
    have ha : 0 ≤ ∑ v, weight R (M x none) (N y v) :=
      sum_nonneg fun _ _ => weight_nonneg _ _ _
    refine le_trans ?_ (le_add_of_nonneg_left ha)
    exact sum_le_sum fun u _ => single_le_sum
      (f:=fun v => weight R (M x (some u)) (N y v)) (fun _ _ => weight_nonneg _ _ _) (mem_univ _)
  · exact sub_le_self _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      ite_nonneg (weight_nonneg _ _ _) le_rfl)

theorem expected_nonneg {R : Block ℂ a b} (hr : R ≠ 0)
    {M : Local V k a} {N : Local V k b} (x y : V ⊕ Fin k)
    (hm : ∑ u, (M x u)ᴴ * M x u = 1) (hn : ∑ v, (N y v)ᴴ * N y v = 1) :
    0 ≤ expected E R M N x y := by
  unfold expected
  split
  · exact sum_nonneg fun _ _ => weight_nonneg _ _ _
  apply sub_nonneg.mpr
  have ht := outcome_total hr hm hn
  rw [Fintype.sum_option] at ht
  refine le_trans ?_ ht.le
  have ha : 0 ≤ ∑ v, weight R (M x none) (N y v) :=
    sum_nonneg fun _ _ => weight_nonneg _ _ _
  refine le_trans ?_ (le_add_of_nonneg_left ha)
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_option]
  refine le_trans ?_ (le_add_of_nonneg_left (weight_nonneg _ _ _))
  apply sum_le_sum
  intro j _
  split
  · exact le_rfl
  · exact weight_nonneg _ _ _

theorem bounded_game (E : V → V → Prop) (k : ℕ) :
    BddAbove (entangledScores E k) := by
  refine ⟨1,?_⟩
  rintro _ ⟨a,b,R,hr,M,N,hm,hn,rfl⟩
  have hu : (∑ x, ∑ y, expected E R M N x y) ≤
      ∑ _x : V ⊕ Fin k, ∑ _y : V ⊕ Fin k, (1:ℝ) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => expected_le_one hr x y (hm x) (hn y)
  have hh : (∑ _x : V ⊕ Fin k, ∑ _y : V ⊕ Fin k, (1:ℝ)) =
      (Fintype.card (V ⊕ Fin k):ℝ)^2 := by simp [sq,mul_add]
  exact (div_le_div_of_nonneg_right (hu.trans_eq hh) (sq_nonneg _)).trans (div_self_le_one _)

end BoundaryDomains.Diagonal
