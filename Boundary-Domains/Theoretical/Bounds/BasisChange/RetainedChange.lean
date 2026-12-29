import Theoretical.Bounds.BasisChange.InertiaRotation
import Theoretical.Bounds.BasisChange.ScaleRotation

/-! # The dimension charge depends only on the retained subspaces -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Module Inertia
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {r : V → ℕ} {E : V → V → Prop}
variable {d n m : ℕ} {p : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {R : Square n} {D : ∀ i, Square (r i)}

variable [Fintype V] {s : V → ℕ}

theorem retained_charge {A B : Block ℂ d n} {M N : ∀ i, Block ℂ (r i) (s i)}
    (ha : Aᴴ*A = 1) (hb : Bᴴ*B = 1) (he : A*Aᴴ = B*Bᴴ)
    (hm : ∀ i, (M i)ᴴ * M i = 1) (hn : ∀ i, (N i)ᴴ * N i = 1)
    (hf : ∀ i, M i * (M i)ᴴ = N i * (N i)ᴴ)
    (E : V → V → Prop) (W : Frames ℂ d r) (p : ℝ) :
    unitCost E B (r:=s) (fun i => natural B (W i * N i)) p =
      unitCost E A (r:=s) (fun i => natural A (W i * M i)) p := by
  obtain ⟨R,hr,hl,rfl⟩ := frame_change ha hb he
  choose D hd hd' ht using fun i => frame_change (hm i) (hn i) (hf i)
  have heq (i : V) : natural (A*R) (W i * N i) = natural A (W i * M i) * D i := by
    rw [ht,← Matrix.mul_assoc,natural_rotation _ _ _ hl (hd' i) (hd i)]
  unfold unitCost
  simp only [heq,inertia_rotation hr hl hd']

end BoundaryDomains.Bounds.Budget
