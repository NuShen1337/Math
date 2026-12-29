import Theoretical.Bounds.Panel.FrameRemainder
import Theoretical.Bounds.Panel.SpareRoom

/-! # Two spare directions in the orthogonal complement -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

theorem front_complete {D : Block ℂ d n} (ho : P*Q=0) (ha : Aᴴ*A=1) (hb : Bᴴ*B=1) (hpa : plane A=P) (hqb : plane B=Q)
    (fa : Entries F A) (fb : Entries F B) (hd : Dᴴ*D=1) (fd : Entries F D)
    (hx : P*D = 0) (hy : Q*D = 0) (hn : 2*s ≤ n) :
    ∃ Z : Answer → Block ℂ d s, Z (false,false) = A ∧ Z (true,false) = B ∧
      (∀ i, Entries F (Z i)) ∧ Bases (plane ∘ Z) Z ∧ Clique (plane ∘ Z) := by
  obtain ⟨C,E,hc,he,hm,fc,fe,x₁,x₂,y₁,y₂⟩ := two_columns hd fd hx hy hn
  obtain ⟨hz,hf⟩ := front_columns ha hb hc he fa fb fc fe
  refine ⟨front A B C E,rfl,rfl,hf,hz,four_clique (fun i => plane_projection (hz.iso i)) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · change plane A * plane B = 0
    rwa [hpa,hqb]
  · change plane A * plane C = 0
    rw [hpa,plane,← Matrix.mul_assoc,x₁,Matrix.zero_mul]
  · change plane A * plane E = 0
    rw [hpa,plane,← Matrix.mul_assoc,x₂,Matrix.zero_mul]
  · change plane B * plane C = 0
    rw [hqb,plane,← Matrix.mul_assoc,y₁,Matrix.zero_mul]
  · change plane B * plane E = 0
    rw [hqb,plane,← Matrix.mul_assoc,y₂,Matrix.zero_mul]
  · exact plane_orth hm

end BoundaryDomains.Bounds.Panels
