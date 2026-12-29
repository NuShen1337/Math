import Statement.Foundations.VariableTrace.AlongOrders

/-! # Polynomial evaluation and the quotient involution -/

noncomputable section
namespace BoundaryDomains.Along

open Filter Topology Matrix Program
open scoped Matrix Matrix.Norms.L2Operator

variable {m : ℕ → ℕ} {ω : Filter ℕ} {V : Type*}

theorem ideal_star {A : Family m} (h : A ∈ ideal m ω) : star A ∈ ideal m ω := by
  simp only [ideal,Submodule.mem_iInf] at h ⊢
  exact fun I => I.property.2.1 A (h I)

theorem quotient_out (X : Product m ω) : quotient ω (Quotient.out X) = X := by
  exact Ideal.Quotient.mk_out X

theorem quotient_onto (m : ℕ → ℕ) (ω : Filter ℕ) : Function.Surjective (quotient (m := m) ω) := by
  exact fun X => ⟨_,quotient_out X⟩

theorem quotient_star (A : Family m) : star (quotient ω A) = quotient ω (star A) := by
  have h : Quotient.out (quotient ω A) - A ∈ ideal m ω :=
    Ideal.Quotient.eq.mp (quotient_out (quotient ω A))
  apply Ideal.Quotient.eq.mpr
  have g := ideal_star h
  rwa [star_sub] at g

instance quotientStarRing (m : ℕ → ℕ) (ω : Filter ℕ) : StarRing (Product m ω) where
  star_involutive := by
    intro X
    obtain ⟨A,rfl⟩ := quotient_onto m ω X
    rw [quotient_star,quotient_star,star_star]
  star_mul := by
    intro X Y
    obtain ⟨A,rfl⟩ := quotient_onto m ω X
    obtain ⟨B,rfl⟩ := quotient_onto m ω Y
    rw [← map_mul,quotient_star,star_mul,map_mul,quotient_star,quotient_star]
  star_add := by
    intro X Y
    obtain ⟨A,rfl⟩ := quotient_onto m ω X
    obtain ⟨B,rfl⟩ := quotient_onto m ω Y
    rw [← map_add,quotient_star,star_add,map_add,quotient_star,quotient_star]

instance quotientStarModule (m : ℕ → ℕ) (ω : Filter ℕ) : StarModule ℂ (Product m ω) where
  star_smul := by
    intro z X
    obtain ⟨A,rfl⟩ := quotient_onto m ω X
    rw [← map_smul,quotient_star,star_smul,map_smul,quotient_star]

theorem polynomial_image (ω : Filter ℕ) (X : V → Family m) (f : Expr V) :
    polynomial (fun v => quotient ω (X v)) f = quotient ω (polynomial X f) := by
  induction f with
  | var => rfl
  | const z => exact ((quotient ω).commutes _).symm
  | add f g hf hg => rw [polynomial,polynomial,hf,hg,map_add]
  | mul f g hf hg => rw [polynomial,polynomial,hf,hg,map_mul]
  | adj f hf => rw [polynomial,polynomial,hf,quotient_star]

theorem polynomial_at (X : V → Family m) (f : Expr V) (i : ℕ) :
    (polynomial X f).val i = eval (fun v => (X v).val i) f := by
  induction f with
  | var => rfl
  | const z => rw [polynomial,Algebra.algebraMap_eq_smul_one]; rfl
  | add f g hf hg =>
    rw [eval,← hf,← hg]
    rfl
  | mul f g hf hg =>
    rw [eval,← hf,← hg]
    rfl
  | adj f hf =>
    rw [eval,← hf]
    rfl

theorem unitary_image (ω : Filter ℕ) {A : Family m} (ha : ∀ i, A.val i ∈ unitary (Square (m i))) :
    quotient ω A ∈ unitary (Product m ω) := by
  rw [Unitary.mem_iff,quotient_star,← map_mul,← map_mul,← map_one (quotient (m := m) ω)]
  exact ⟨congrArg _ (Subtype.ext (funext fun i => (Unitary.mem_iff.mp (ha i)).1)),
    congrArg _ (Subtype.ext (funext fun i => (Unitary.mem_iff.mp (ha i)).2))⟩

end BoundaryDomains.Along
