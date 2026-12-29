import Statement.Inverse.Shortening.ShortData
import Theoretical.Inverse.Shortening.ShortEquation

/-! # The common factor and the two test sums -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem defects_mono (L : List (Gate V)) (X : Table V d) (ht : 0 ≤ t) (h : t ≤ s) :
    defects L s X ≤ defects L t X := by
  rw [defects_numerator,defects_numerator]
  exact Finset.sum_le_sum fun _ _ => badCount_mono _ ht h

theorem allowance_positive (f : Expr V) : 0 < allowance f := by
  exact (buildPrice_pos _).trans_le (le_max_right _ _)

variable [Fintype J] (L : J → Expr V)

theorem factor_one : 1 ≤ factor L := by
  rw [factor]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (allowance_positive _).le)

theorem factor_bound (j : J) : allowance (L j) ≤ factor L := by
  rw [factor]
  exact (Finset.single_le_sum (f := fun i => allowance (L i))
    (fun _ _ => (allowance_positive _).le) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem rows_nonempty [IndexOrder J] : 0 < (rows L).length := by
  rw [rows]
  split
  · simp
  · rename_i hc
    rw [bundle_length]
    have h : Nonempty J := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hc)
    apply Finset.sum_pos _ (Finset.univ_nonempty)
    intro j _
    rw [equations,oneEquation,circuit,(finish_size _ _).1]
    omega

theorem short_total [IndexOrder J] (X : Table V d) (Y : Table (Bundle (equations L)) d) (ht : 0 ≤ t) :
    numerator (shorten L) t (joined X Y) =
      ∑ j, (equations L j).charge X (restrict (equations L) Y j) t := by
  rw [shorten,← defects_numerator]
  unfold rows
  split
  · rename_i he
    have := Fintype.card_eq_zero_iff.mp he
    rw [Finset.sum_of_isEmpty]
    change badCount (eval (joined X Y) (Gate.root blank).term) t + 0 = 0
    rw [root_value,blank_zero,smul_zero,badCount_zero (by simpa using ht)]
  · exact bundle_charge _ _ _ _

theorem short_readout (j : J) (hx : Feasible F X) (Y : Table (equations L j).Aux d)
    (ht : 0 ≤ t) : badCount (eval X (L j)) (factor L*t) ≤ (equations L j).charge X Y t := by
  rw [← terms_value]
  have h : readPrice (terms (L j)) ≤ factor L :=
    (le_max_left _ _).trans (factor_bound L j)
  exact (badCount_mono _ (mul_nonneg (readPrice_nonneg _) ht)
    (mul_le_mul_of_nonneg_right h ht)).trans (equation_read _ hx Y ht)

theorem short_write (j : J) (hx : Feasible .complex X) (ht : 0 ≤ t) :
    ∃ Y : Table (equations L j).Aux d, Feasible .complex Y ∧
      (equations L j).charge X Y (factor L*t) ≤ badCount (eval X (L j)) t := by
  obtain ⟨Y,hy,h⟩ := equation_build (terms (L j)) hx ht
  rw [terms_value] at h
  have he : buildPrice (terms (L j)) ≤ factor L :=
    (le_max_right _ _).trans (factor_bound L j)
  exact ⟨Y,hy,(defects_mono _ _ (mul_nonneg (buildPrice_pos _).le ht)
    (mul_le_mul_of_nonneg_right he ht)).trans h⟩

theorem short_input [IndexOrder J] {Z : Table (Wires L) d} (hz : Feasible F Z) (ht : 0 ≤ t) :
    ∃ X : Table V d, Feasible F X ∧
      numerator L (factor L*t) X ≤ numerator (shorten L) t Z := by
  obtain ⟨X,Y,rfl⟩ := split_input Z
  have hx := (split_feasible hz).1
  refine ⟨X,hx,?_⟩
  rw [short_total L X Y ht]
  exact Finset.sum_le_sum fun j _ => short_readout L j hx _ ht

theorem short_extension [IndexOrder J] (hx : Feasible .complex X) (ht : 0 ≤ t) :
    ∃ Z : Table (Wires L) d, Feasible .complex Z ∧
      numerator (shorten L) (factor L*t) Z ≤ numerator L t X := by
  choose Y hy he using fun j => short_write L j hx ht
  refine ⟨joined X (together Y),joined_feasible hx (together_feasible hy),?_⟩
  rw [short_total L _ _ (mul_nonneg (zero_le_one.trans (factor_one L)) ht)]
  exact Finset.sum_le_sum fun j _ => he j

end BoundaryDomains.Short
