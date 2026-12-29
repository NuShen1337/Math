import Theoretical.Foundations.Corners.ResidualAlgebra
import Theoretical.Foundations.HermitianForms.DiagonalMetric
import Theoretical.Foundations.Costs.CountRules

/-! # A contractive inverse on the retained singular directions -/

noncomputable section
namespace BoundaryDomains.Residual
open Matrix Forms
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {U : Square d} {t : ℝ}

theorem gram_in_frame (hu : U ∈ unitary (Square d)) :
    ∃ W : Frame d, (corrected U)ᴴ * corrected U =
      resolve W (fun i => let a := squaredValues (half U) i
                          1+(a+a)-(a*a+a*a+a*a)) := by
  let h := isHermitian_conjTranspose_mul_self (half U)
  let W := h.eigenvectorUnitary
  have he : (half U)ᴴ * half U = resolve W (squaredValues (half U)) := h.spectral_theorem
  refine ⟨W,?_⟩
  rw [corrected_square hu]
  dsimp only
  rw [he,← resolve_one W,resolve_mul,resolve_add,resolve_add,resolve_add,resolve_add,
    resolve_sub]

theorem inverse_cut [NeZero d] (hu : U ∈ unitary (Square d)) (ht : t ≤ 1/2)
    (h0 : 0 ≤ t) :
    ∃ P L R : Square d, IsProjection P ∧ ‖L‖ ≤ 1 ∧ ‖R‖ ≤ 1 ∧
      L*corrected U = P ∧ corrected U*R = P ∧
      P.rank + badCount (half U) t = d := by
  obtain ⟨W,hw⟩ := gram_in_frame hu
  let s := squaredValues (half U)
  let f := fun i => 1 + (s i+s i) - (s i*s i+s i*s i+s i*s i)
  let p : Fin d → ℝ := fun i => if t^2 < s i then 0 else 1
  let g : Fin d → ℝ := fun i => if t^2 < s i then 0 else (f i)⁻¹
  let P := resolve W p
  let D := resolve W g
  let A := corrected U
  have hf (i : Fin d) (hi : ¬t^2 < s i) : 1 ≤ f i := by
    have hs : 0 ≤ s i := eigenvalues_conjTranspose_mul_self_nonneg _ _
    have hu : s i ≤ 1/4 := by nlinarith [not_lt.mp hi]
    unfold f
    nlinarith
  have hg (i : Fin d) : g i * f i = p i := by
    unfold p g
    split
    · exact zero_mul _
    · exact inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans_le (hf i ‹_›)))
  have hp : P*D = D := by
    unfold P D
    rw [resolve_mul]
    congr 1
    funext i
    by_cases hi : t^2 < s i <;> simp [p,g,hi]
  have hD : ‖D‖ ≤ 1 := by
    apply resolve_norm W g zero_le_one
    intro i
    unfold g
    split
    · simp
    · have hi := hf i ‹_›
      rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hi))]
      exact inv_le_one_of_one_le₀ hi
  have h₁ : D*(Aᴴ*A) = P := by
    change D*((corrected U)ᴴ*(corrected U)) = P
    rw [hw]
    exact (resolve_mul W g f).trans (congrArg (resolve W) (funext hg))
  have h₂ : A*Aᴴ*D = P := by
    rw [show A*Aᴴ = Aᴴ*A from corrected_normal hu]
    have he := congrArg Matrix.conjTranspose h₁
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      show Dᴴ = D from resolve_star W g,show Pᴴ = P from resolve_star W p] at he
    exact he
  refine ⟨P,D*Aᴴ,Aᴴ*D,⟨resolve_star W p,?_⟩,?_,?_,by rw [Matrix.mul_assoc,h₁],
    by rw [← Matrix.mul_assoc,h₂],?_⟩
  · unfold P
    rw [resolve_mul]
    congr 1
    funext i
    simp [p]
  · have he : (D*Aᴴ)*(D*Aᴴ)ᴴ = D := by
      rw [conjTranspose_mul,conjTranspose_conjTranspose,show Dᴴ = D from resolve_star W g,
        ← Matrix.mul_assoc,Matrix.mul_assoc D,h₁,hp]
    have h := l2_opNorm_conjTranspose_mul_self (D*Aᴴ)ᴴ
    rw [conjTranspose_conjTranspose,l2_opNorm_conjTranspose,he] at h
    nlinarith
  · have he : (Aᴴ*D)ᴴ*(Aᴴ*D) = D := by
      rw [conjTranspose_mul,conjTranspose_conjTranspose,show Dᴴ = D from resolve_star W g,
        ← Matrix.mul_assoc,Matrix.mul_assoc D,show A*Aᴴ = Aᴴ*A from corrected_normal hu,
        h₁,hp]
    have h := l2_opNorm_conjTranspose_mul_self (Aᴴ*D)
    rw [he] at h
    nlinarith
  · unfold P
    rw [resolve_rank,badCount]
    have he : (Finset.univ.filter fun i => p i ≠ 0) =
        (Finset.univ.filter fun i => ¬ t^2 < s i) := by
      ext i
      simp [p]
    rw [he,add_comm]
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => t^2 < s i)

end BoundaryDomains.Residual
