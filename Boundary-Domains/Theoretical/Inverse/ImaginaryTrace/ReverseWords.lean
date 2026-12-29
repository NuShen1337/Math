import Theoretical.Inverse.ImaginaryTrace.ApproximateSign

/-! # Propagation through products and adjoints counts occurrences, including repetitions -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix RankRing Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι : Type} {m d n : ℕ} {J P U X : Square d} {A B : Block ℂ d m}

theorem polar_adjoint {A : Square d} {B : Square m} (V : Block ℂ d m)
    (ha : A ∈ unitary (Square d)) (hb : B ∈ unitary (Square m)) :
    (Aᴴ*V-V*Bᴴ).rank ≤ (A*V-V*B).rank := by
  have he : Aᴴ*V-V*Bᴴ = -(Aᴴ*(A*V-V*B)*Bᴴ) := by
    have ha' : Aᴴ*A=1 := ha.1
    have hb' : B*Bᴴ=1 := hb.2
    rw [Matrix.mul_sub,← Matrix.mul_assoc Aᴴ A,ha',Matrix.one_mul,Matrix.sub_mul,
      Matrix.mul_assoc Aᴴ,Matrix.mul_assoc V,hb',Matrix.mul_one,neg_sub]
  rw [he,rank_minus]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem sum_intertwine {A B : Square d} {C D : Square m} {V : Block ℂ d m} {k l : ℕ}
    (ha : (A*V-V*C).rank ≤ k) (hb : (B*V-V*D).rank ≤ l) :
    ((A+B)*V-V*(C+D)).rank ≤ k+l := by
  rw [Matrix.add_mul,Matrix.mul_add,add_sub_add_comm]
  exact (rows_add _ _).trans (Nat.add_le_add ha hb)

theorem product_intertwine {A B : Square d} {C D : Square m} {V : Block ℂ d m} {k l : ℕ}
    (ha : (A*V-V*C).rank ≤ k) (hb : (B*V-V*D).rank ≤ l) :
    (A*B*V-V*(C*D)).rank ≤ k+l := by
  have he : A*B*V-V*(C*D) = (A*V-V*C)*D + A*(B*V-V*D) := by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,Matrix.mul_assoc,
      Matrix.mul_assoc]
    abel
  rw [he]
  exact (rows_add _ _).trans (Nat.add_le_add ((rank_mul_le_left _ _).trans ha)
    ((rank_mul_le_right _ _).trans hb))

theorem word_intertwine {V : Block ℂ d m} {T : Table ι d} {Y : Table ι m}
    (ht : Feasible .complex T) (hy : Feasible .complex Y) (b : ι → ℕ)
    (h : ∀ i, (T i*V-V*Y i).rank ≤ b i) (f : Expr ι) :
    (eval T f * V - V * eval Y f).rank ≤ occurrences b f ∧
      ((eval T f)ᴴ * V - V * (eval Y f)ᴴ).rank ≤ occurrences b f := by
  induction f with
  | var i => exact ⟨h i,(polar_adjoint V (ht i).1 (hy i).1).trans (h i)⟩
  | const q =>
    simp [eval,occurrences,Matrix.mul_smul,Matrix.smul_mul]
  | add f g hf hg =>
    simp only [eval,occurrences,conjTranspose_add]
    exact ⟨sum_intertwine hf.1 hg.1,sum_intertwine hf.2 hg.2⟩
  | mul f g hf hg =>
    simp only [eval,occurrences,conjTranspose_mul]
    exact ⟨product_intertwine hf.1 hg.1,(product_intertwine hg.2 hf.2).trans_eq (Nat.add_comm _ _)⟩
  | adj f hf =>
    simp only [eval,occurrences,conjTranspose_conjTranspose]
    exact hf.symm

theorem rank_of_intertwining {V : Block ℂ d m} {H : Square d} {K : Square m} {b : ℕ}
    (hv : Vᴴ*V=1) (h : (H*V - V*K).rank ≤ b) : K.rank ≤ H.rank + b := by
  have hl : K.rank ≤ (V*K).rank := by
    have he := rank_mul_le_right Vᴴ (V*K)
    rwa [← Matrix.mul_assoc,hv,Matrix.one_mul] at he
  have h₁ := rows_add (H*V) (-(H*V-V*K))
  rw [rank_minus,← sub_eq_add_neg,sub_sub_cancel] at h₁
  exact hl.trans (h₁.trans (Nat.add_le_add (rank_mul_le_left _ _) h))

end BoundaryDomains.Moment
