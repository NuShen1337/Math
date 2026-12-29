import Theoretical.Foundations.Attained.PairSupport
import Theoretical.Foundations.Alternation.Transfer

/-! # Folding the extra labels back into the valid conflict graph -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem pair_optimum {a : Board} (h : inhabitedPairs a) (d : ℕ) :
    optimum .complex (allPairs a).G.Adj d 0 =
      optimum .complex (conflict (signed a) (response a)).Adj d 0 := by
  obtain ⟨B⟩ := (legal_exists a).mp h
  let e := Equiv.ofBijective _ (records_bijective a.1)
  let f : Fin (bound a.1) → Flip (signed a) (response a) := fun i =>
    if hi : valid a i then ⟨records a.1 i,hi⟩ else B
  let g : Flip (signed a) (response a) → Fin (bound a.1) := fun b => e.symm b.val
  have hv (b : Flip (signed a) (response a)) : valid a (g b) := by
    change Legal _ _ (e (e.symm b.val))
    rw [e.apply_symm_apply]
    exact b.property
  have hg (b : Flip (signed a) (response a)) :
      (⟨records a.1 (g b),hv b⟩ : Flip (signed a) (response a)) = b :=
    Subtype.ext (e.apply_symm_apply b.val)
  refine (three_parameters (G := (allPairs a).G) (H := conflict (signed a) (response a))
    ⟨f,?_⟩ ⟨g,?_⟩).2.2 .complex d
  · intro i j hij
    obtain ⟨hi,hj⟩ := support hij
    simp only [f,dite_eq_left hi,dite_eq_left hj]
    exact (pair_equivalence hi hj).mp hij
  · intro u v huv
    apply (pair_equivalence (hv u) (hv v)).mpr
    simpa only [hg]

end BoundaryDomains.Attained
