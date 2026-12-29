import Theoretical.Foundations.HermitianForms.ThreeForms
import Theoretical.Foundations.RankObstruction.Word

/-! # Spectral coordinates, relative energy, and a unitary for a change of metric -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

theorem resolve_star (U : Frame d) (a : Fin d → ℝ) : (resolve U a)ᴴ = resolve U a := by
  have h : (diagonal (fun k => (a k : ℂ)))ᴴ = diagonal (fun k => (a k : ℂ)) := by
    ext i j
    by_cases hx : i=j
    · subst j; simp
    · simp [hx,Ne.symm hx]
  simp only [resolve,conjTranspose_mul,conjTranspose_conjTranspose,h,Matrix.mul_assoc]

theorem resolve_inverse (U : Frame d) {a : Fin d → ℝ} (ha : ∀ k, 0 < a k) :
    (resolve U a)⁻¹ = resolve U (fun k => (a k)⁻¹) := by
  apply inv_eq_right_inv
  rw [resolve_mul]
  simp only [mul_inv_cancel₀ (ha _).ne',resolve_one]

theorem resolve_rank (U : Frame d) (a : Fin d → ℝ) :
    (resolve U a).rank = (univ.filter fun k => a k ≠ 0).card := by
  classical
  have hu : IsUnit (U : Sq d) := ⟨⟨U.val,U.valᴴ,frame_back U,frame_cancel U⟩,rfl⟩
  rw [resolve,rank_mul_eq_left_of_isUnit_det _ _
      ((isUnit_iff_isUnit_det _).mp ((Matrix.isUnit_conjTranspose _).mpr hu)),
    rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hu),
    rank_diagonal,Fintype.card_subtype]
  simp only [ne_eq,Complex.ofReal_eq_zero]

theorem resolve_norm [NeZero d] (U : Frame d) (a : Fin d → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i, |a i| ≤ b) : ‖resolve U a‖ ≤ b := by
  unfold resolve
  have hU : ‖(U : Sq d)‖ = 1 := CStarRing.norm_coe_unitary U
  have hV : ‖(U : Sq d)ᴴ‖ = 1 := by rw [← Matrix.star_eq_conjTranspose,norm_star,hU]
  refine (norm_mul_le _ _).trans ?_
  rw [hV,mul_one]
  refine (norm_mul_le _ _).trans ?_
  rw [hU,one_mul,l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hb).mpr fun i => by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact h i

theorem energy_diagonal (U : Frame d) {a : Fin d → ℝ} (ha : ∀ k, 0 < a k) :
    energy 1 (resolve U a) = ∑ i, ((a i-1)/(1+a i))^2 := by
  have he : (resolve U a - 1) * (1 + resolve U a)⁻¹ =
      resolve U (fun k => (a k-1)/(1+a k)) := by
    rw [← resolve_one U,resolve_sub,resolve_add,resolve_inverse _ (fun k => by
      linarith [ha k]),resolve_mul]
    simp only [div_eq_mul_inv]
  rw [energy,he,trSquare,resolve_mul,resolve_trace]
  simp only [sq]

theorem energy_nonnegative {B : Sq d} (hB : B.PosDef) : 0 ≤ energy 1 B := by
  have he : B = resolve hB.1.eigenvectorUnitary hB.1.eigenvalues := hB.1.spectral_theorem
  rw [he,energy_diagonal _ hB.eigenvalues_pos]
  exact sum_nonneg fun i _ => sq_nonneg _

theorem transport_unitary {a : Fin d → ℝ} (U : Frame d) (ha : ∀ k, 0 < a k)
    {N : Sq d} (h : Nᴴ * resolve U a * N = resolve U a) :
    ∃ W : Frame d, N = resolve U (fun k => (Real.sqrt (a k))⁻¹) *
      (W : Sq d) * resolve U (fun k => Real.sqrt (a k)) := by
  let S := resolve U (fun k => Real.sqrt (a k))
  let T := resolve U (fun k => (Real.sqrt (a k))⁻¹)
  have hs : Sᴴ*S = resolve U a := by
    unfold S
    rw [resolve_star,resolve_mul]
    congr 1
    exact funext fun k => Real.mul_self_sqrt (ha k).le
  have ht : T*S = 1 := by
    unfold T S
    rw [resolve_mul]
    have hn (k : Fin d) := (Real.sqrt_pos.mpr (ha k)).ne'
    simp only [inv_mul_cancel₀ (hn _),resolve_one]
  have hW : S*N*T ∈ unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose,conjTranspose_mul,
      conjTranspose_mul]
    calc
      _ = Tᴴ * (Nᴴ * (Sᴴ*S) * N) * T := by simp only [Matrix.mul_assoc]
      _ = Tᴴ * (Sᴴ*S) * T := by rw [hs,h]
      _ = (S*T)ᴴ * (S*T) := by simp only [conjTranspose_mul,Matrix.mul_assoc]
      _ = 1 := by rw [mul_eq_one_comm.mp ht,conjTranspose_one,one_mul]
  refine ⟨⟨_,hW⟩,?_⟩
  change N = T*(S*N*T)*S
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ht,Matrix.one_mul,Matrix.mul_assoc,ht,Matrix.mul_one]

end BoundaryDomains.Forms
