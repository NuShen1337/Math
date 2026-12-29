import Theoretical.Inverse.BinaryContexts.JointCover
import Paper.Foundations.Reader.JointEvents
import Theoretical.Foundations.Reader.FieldQuestions

/-! # Projection and marginal identities for ordered joint atoms -/

noncomputable section
namespace BoundaryDomains.Binary

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {C V : Type} {d n b : ℕ} {F : Coeff} {z : ℝ}
variable {D : Questions C V} {T : Table D.Vertex d}
variable {X : Table V d}

theorem atom_projection {c : C} (ho : ∀ v, Symmetry 1 (X v))
    (hm : ∀ i j, X (D.name c i)*X (D.name c j) = X (D.name c j)*X (D.name c i))
    (a : Fin (D.width c) → Bool) : IsProjection (D.atom X c a) := by
  apply product_projection
  · exact fun i => (ho _).spectral_proj _
  exact fun i j => spectral_commute (ho _) (ho _) (hm i j) _ _

theorem absorb_atom {c : C} (ho : ∀ v, Symmetry 1 (X v))
    (hm : ∀ i j, X (D.name c i)*X (D.name c j) = X (D.name c j)*X (D.name c i))
    (a : Fin (D.width c) → Bool) (i : Fin (D.width c)) :
    spectral 1 (X (D.name c i)) (a i)*D.atom X c a = D.atom X c a ∧
      D.atom X c a*spectral 1 (X (D.name c i)) (a i) = D.atom X c a := by
  have he := product_absorb (fun j => spectral 1 (X (D.name c j)) (a j))
    (fun _ => (ho _).spectral_proj _)
    (fun k l => spectral_commute (ho _) (ho _) (hm k l) _ _) i
  refine ⟨he,?_⟩
  have h := congrArg conjTranspose (show spectral 1 (X (D.name c i)) (a i)*D.atom X c a
    = D.atom X c a from he)
  rwa [conjTranspose_mul,(atom_projection ho hm a).hermitian,
    ((ho _).spectral_proj _).hermitian] at h

theorem atom_entries {c : C} (ho : ∀ v, Entries F (X v))
    (a : Fin (D.width c) → Bool) : Entries F (D.atom X c a) := by
  apply product_entries
  exact fun _ => field_spectral (Entries.one F) (ho _) _

theorem conflicting_atoms (h : Model D F X) {c e : C}
    {a : Fin (D.width c) → Bool} {b : Fin (D.width e) → Bool}
    {i : Fin (D.width c)} {j : Fin (D.width e)}
    (hv : D.name c i = D.name e j) (hn : a i ≠ b j) :
    D.atom X c a * D.atom X e b = 0 := by
  have ha := (absorb_atom h.operator (h.commute c) a i).2
  have hb := (absorb_atom h.operator (h.commute e) b j).1
  rw [hv] at ha
  rw [← ha,← hb,Matrix.mul_assoc,← Matrix.mul_assoc (spectral _ _ _),
    disjoint_spectral (h.operator _) hn,Matrix.zero_mul,Matrix.mul_zero]

end BoundaryDomains.Binary
