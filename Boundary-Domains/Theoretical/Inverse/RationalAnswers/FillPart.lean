import Theoretical.Inverse.RationalAnswers.ApproxPart

/-! # A projection near the identity is eventually the identity -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

open Filter Topology

theorem complete_limit (s : Finset I) {f : I → Square d} (hf : Resolved s f)
    (hr : ∀ i ∈ s, Entries .real (f i)) (he : ∑ i ∈ s, f i=1) :
    ∃ g : ℕ → I → Square d,
      (∀ i ∈ s, Tendsto (fun j => g j i) atTop (𝓝 (f i))) ∧
      ∀ᶠ j in atTop, Resolved s (g j) ∧ (∀ i ∈ s, Entries .rational (g j i)) ∧
        ∑ i ∈ s, g j i=1 := by
  obtain ⟨g,hg,ht⟩ := family_limit s hf hr
  have hs : Tendsto (fun j => ∑ i ∈ s, g j i) atTop (𝓝 (∑ i ∈ s, f i)) :=
    tendsto_finsetSum _ hg
  rw [he] at hs
  refine ⟨g,hg,?_⟩
  filter_upwards [ht,eventually_unit hs] with j hj hu
  refine ⟨hj.1,hj.2,?_⟩
  let A := ∑ i ∈ s, g j i
  have hi : A*A=A := hj.1.total.idem
  have hl := congrArg (A⁻¹ * ·) hi
  rwa [← Matrix.mul_assoc,Matrix.nonsing_inv_mul A hu,Matrix.one_mul] at hl

end BoundaryDomains.Payment
