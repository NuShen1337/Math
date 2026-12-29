import Theoretical.Foundations.GroupActions.MetricStep

/-! # Averaging a form over a finite group -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

theorem pull_mul (M N X : Sq d) : pull (M*N) X = pull N (pull M X) := by
  simp only [pull,conjTranspose_mul,Matrix.mul_assoc]

theorem pull_add (M X Y : Sq d) : pull M (X+Y) = pull M X + pull M Y := by
  simp only [pull,mul_add,add_mul]

theorem pull_sub (M X Y : Sq d) : pull M (X-Y) = pull M X - pull M Y := by
  simp only [pull,mul_sub,sub_mul]

theorem pull_scale (M X : Sq d) (r : ℝ) : pull M (r • X) = r • pull M X := by
  rw [pull,mul_smul_comm,smul_mul_assoc,pull]

theorem pull_positive {M X : Sq d} (hM : IsUnit M) (hX : X.PosDef) : (pull M X).PosDef := by
  exact hX.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hM)

theorem Isometric.back {ρ : G →* Sq d} (h : Isometric ρ) (g : G) :
    (ρ g)ᴴ * ρ g = 1 := by
  simpa only [pull,Matrix.mul_one] using h g

theorem Isometric.front {ρ : G →* Sq d} (h : Isometric ρ) (g : G) :
    ρ g * (ρ g)ᴴ = 1 := by
  exact mul_eq_one_comm.mp (h.back g)

theorem pull_norm [NeZero d] {ρ : G →* Sq d} (h : Isometric ρ) (g : G) (X : Sq d) :
    ‖pull (ρ g) X‖ ≤ ‖X‖ := by
  have hu : ρ g ∈ unitaryGroup (Fin d) ℂ := mem_unitaryGroup_iff'.mpr (h.back g)
  have he : ‖ρ g‖ = 1 := CStarRing.norm_coe_unitary (⟨ρ g,hu⟩ : Frame d)
  have hf : ‖(ρ g)ᴴ‖ = 1 := by rw [← Matrix.star_eq_conjTranspose,norm_star,he]
  unfold pull
  apply (norm_mul_le _ _).trans
  rw [he,mul_one]
  exact (norm_mul_le _ _).trans (by rw [hf,one_mul])

theorem pull_pair {ρ : G →* Sq d} (h : Isometric ρ) (g : G) (X Y : Sq d) :
    (pull (ρ g) X * pull (ρ g) Y).trace = (X*Y).trace := by
  unfold pull
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (ρ g) (ρ g)ᴴ,h.front,
    Matrix.mul_one,trace_mul_cycle,← Matrix.mul_assoc,h.front,Matrix.one_mul]

variable [Fintype G]

theorem average_invariant (ρ : G →* Sq d) (X : Sq d) : Invariant ρ (average ρ X) := by
  intro g
  simp only [average,pull_scale]
  congr 1
  have he : pull (ρ g) (∑ a, pull (ρ a) X) = ∑ a, pull (ρ g) (pull (ρ a) X) := by
    simp only [pull,Matrix.mul_sum,Matrix.sum_mul]
  rw [he]
  simp only [← pull_mul,← map_mul]
  exact Equiv.sum_comp (Equiv.mulRight g) (fun a => pull (ρ a) X)

theorem exists_admissible (ρ : G →* Sq d) : ∃ A, Admissible ρ A := by
  refine ⟨average ρ 1,?_,average_invariant _ _⟩
  exact (posDef_sum univ_nonempty fun g _ =>
    pull_positive ((Group.isUnit g).map ρ) PosDef.one).smul (by positivity)

theorem average_hermitian (ρ : G →* Sq d) {X : Sq d} (hX : X.IsHermitian) :
    (average ρ X).IsHermitian := by
  unfold average IsHermitian
  simp only [conjTranspose_smul,star_trivial,conjTranspose_sum,pull,conjTranspose_mul,
    conjTranspose_conjTranspose,hX.eq,Matrix.mul_assoc]

theorem average_add (ρ : G →* Sq d) (X Y : Sq d) :
    average ρ (X+Y) = average ρ X + average ρ Y := by
  simp only [average,pull_add,Finset.sum_add_distrib,smul_add]

theorem average_sub (ρ : G →* Sq d) (X Y : Sq d) :
    average ρ (X-Y) = average ρ X - average ρ Y := by
  simp only [average,pull_sub,Finset.sum_sub_distrib,smul_sub]

theorem average_norm [NeZero d] {ρ : G →* Sq d} (h : Isometric ρ) (X : Sq d) :
    ‖average ρ X‖ ≤ ‖X‖ := by
  have hn : 0 < (Fintype.card G : ℝ) := by positivity
  rw [average,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
  have hs := (norm_sum_le univ fun g => pull (ρ g) X).trans
    (sum_le_sum fun g _ => pull_norm h g X)
  refine (mul_le_mul_of_nonneg_left hs (inv_pos.mpr hn).le).trans ?_
  rw [Finset.sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ hn.ne']

theorem average_pair {ρ : G →* Sq d} (h : Isometric ρ) {Y : Sq d}
    (hY : Invariant ρ Y) (X : Sq d) : (Y*average ρ X).trace.re = (Y*X).trace.re := by
  have he (g : G) : (Y*pull (ρ g) X).trace = (Y*X).trace := by
    simpa only [hY g] using pull_pair h g Y X
  have hn : 0 < (Fintype.card G : ℝ) := by positivity
  rw [average,mul_smul_comm,Matrix.mul_sum,trace_smul,Complex.smul_re,smul_eq_mul,trace_sum,Complex.re_sum]
  simp only [he,Finset.sum_const,card_univ,nsmul_eq_mul,
    inv_mul_cancel_left₀ hn.ne']

theorem average_square {ρ : G →* Sq d} (h : Isometric ρ) (X : Sq d) :
    (average ρ X * X).trace.re = trSquare (average ρ X) := by
  exact (average_pair h (average_invariant _ _) X).symm

end BoundaryDomains.Forms
