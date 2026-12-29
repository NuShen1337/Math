import Theoretical.Foundations.Reader.AxisLaws

/-! # The image and orthogonal complement of a signed graph -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}
variable {Z : Answer → Block ℂ d m}

theorem AxisMap.flipped (h : AxisMap P Q U) (s : Bool) : AxisMap P Q (flip s U) := by
  cases s
  · exact h
  · change AxisMap P Q (-U)
    exact ⟨by rw [conjTranspose_neg,neg_mul_neg,h.source],
      by rw [conjTranspose_neg,neg_mul_neg,h.target],by rw [Matrix.neg_mul,h.right],
      by rw [Matrix.mul_neg,h.left]⟩

theorem AxisMap.source_proj (h : AxisMap P Q U) : IsProjection P := by
  constructor
  · rw [← h.source,conjTranspose_mul,conjTranspose_conjTranspose]
  · conv_lhs => lhs; rw [← h.source]
    rw [Matrix.mul_assoc,h.right,h.source]

theorem AxisMap.graph_factor (h : AxisMap P Q U) (s : Bool) :
    graph P Q U s = (2:ℂ)⁻¹ • ((P+flip s U)*(P+flip s U)ᴴ) := by
  have hf := h.flipped s
  rw [graph,conjTranspose_add,h.source_proj.hermitian,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_add,h.source_proj.idem,hf.adjoint.left,hf.right,hf.target]
  cases s <;> simp [flip] <;> abel

theorem AxisMap.cross (h : AxisMap P Q U) (hp : P*Q = 0) :
    P*U = 0 ∧ Uᴴ*P = 0 := by
  have he : P*U = 0 := by
    calc
      _ = P*(Q*U) := by rw [h.left]
      _ = _ := by rw [← Matrix.mul_assoc,hp,Matrix.zero_mul]
  have h' := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,h.source_proj.hermitian,conjTranspose_zero] at h'
  exact ⟨he,h'⟩

theorem AxisMap.graph_fixes (h : AxisMap P Q U) (hp : P*Q = 0) (s : Bool) :
    graph P Q U s * (P+flip s U) = P+flip s U := by
  have hf := h.flipped s
  have he : (P+flip s U)ᴴ * (P+flip s U) = (2:ℂ) • P := by
    rw [conjTranspose_add,h.source_proj.hermitian,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      h.source_proj.idem,(hf.cross hp).1,(hf.cross hp).2,hf.source,add_zero,zero_add,two_smul]
  rw [h.graph_factor,Matrix.smul_mul,Matrix.mul_assoc,he,Matrix.mul_smul,Matrix.add_mul,
    h.source_proj.idem,hf.right,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem AxisMap.graph_columns (h : AxisMap P Q U) (hp : P*Q = 0)
    (s : Bool) (T : Block ℂ d m) :
    graph P Q U s * T = T ↔ ∃ X : Block ℂ d m, P*X = X ∧ T = X + flip s U * X := by
  constructor
  · intro ht
    let W := (2:ℂ)⁻¹ • ((P+flip s U)ᴴ * T)
    have hw : T = (P+flip s U)*W := by
      symm
      unfold W
      rw [Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.smul_mul,← h.graph_factor,ht]
    refine ⟨P*W,by rw [← Matrix.mul_assoc,h.source_proj.idem],?_⟩
    rw [hw,Matrix.add_mul,← Matrix.mul_assoc,(h.flipped s).right]
  · rintro ⟨X,hx,rfl⟩
    rw [show X + flip s U * X = (P+flip s U)*X by rw [Matrix.add_mul,hx],
      ← Matrix.mul_assoc,h.graph_fixes hp]

theorem AxisMap.graph_zero (h : AxisMap P Q U) (hp : P*Q = 0)
    (s : Bool) (T : Block ℂ d m) :
    graph P Q U s * T = 0 ↔ Q*T = -(flip s U * T) := by
  have hf := h.flipped s
  have he : (graph P Q U s)ᴴ = graph P Q U s := by
    rw [h.graph_factor,conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp
  constructor
  · intro ht
    have hs := congrArg Matrix.conjTranspose (h.graph_fixes hp s)
    rw [conjTranspose_mul,he] at hs
    have hz : (P+flip s U)ᴴ*T = 0 := by
      calc
        _ = (P+flip s U)ᴴ*graph P Q U s*T := by rw [hs]
        _ = 0 := by rw [Matrix.mul_assoc,ht,Matrix.mul_zero]
    have hx := congrArg (fun M : Block ℂ d m => flip s U * M) hz
    simp only [← Matrix.mul_assoc,conjTranspose_add,h.source_proj.hermitian,
      Matrix.mul_add,hf.right,hf.target,Matrix.mul_zero,Matrix.add_mul] at hx
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hx)
  · intro ht
    have h' : (flip s U)ᴴ * T = -(P * T) := by
      calc
        _ = (flip s U)ᴴ * (Q*T) := by rw [← Matrix.mul_assoc,hf.adjoint.right]
        _ = _ := by rw [ht,Matrix.mul_neg,← Matrix.mul_assoc,hf.source]
    rw [h.graph_factor,Matrix.smul_mul,Matrix.mul_assoc,conjTranspose_add,h.source_proj.hermitian,
      Matrix.add_mul P _ T,h',add_neg_cancel,Matrix.mul_zero,smul_zero]

end BoundaryDomains.Reader
