import Statement.Foundations.Coefficients.EntriesData
import Statement.Foundations.Reader.CliqueData
import Theoretical.Foundations.Tables.Amplification
import Theoretical.Inverse.Forms.GramFrame

/-! # Amplification of projections and their coordinates

The same multiplicity acts on every matrix. Preservation of entries and
orthogonality works even at multiplicity zero. The basis construction uses
the multiplicity prescribed by the coefficient field.
-/

noncomputable section
namespace BoundaryDomains

open Matrix Reader Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m : ℕ} {I : Type} {F : Coeff}

theorem Payment.amplify_proj {P : Square d} (hp : IsProjection P) (k : ℕ) :
    IsProjection (amplify k P) :=
  map_projection _ (amplify_mul k) (amplify_star k) hp

theorem Compiler.amplified_clique {T : Table I d} (h : Clique T) (k : ℕ) :
    Clique (fun i => amplify k (T i)) := by
  constructor
  · exact fun i => Payment.amplify_proj (h.proj i) k
  · intro i j hn
    rw [← amplify_mul,h.orth i j hn,map_zero]

theorem Compiler.amplified_entries {P : Square d} (h : Entries F P) (k : ℕ) :
    Entries F (amplify k P) := by
  rw [← repeat_eq]
  exact repeat_field k h

theorem Compiler.basis_at_rank {P : Square d} (hp : IsProjection P) (hf : Entries F P)
    (hr : P.rank = m) :
    ∃ B : Block ℂ (d*copies F) (m*copies F), Entries F B ∧
      Bᴴ*B = 1 ∧ B*Bᴴ = amplify (copies F) P := by
  subst m
  exact amplified_basis hp hf

end BoundaryDomains
