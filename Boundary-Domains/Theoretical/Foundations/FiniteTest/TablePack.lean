import Theoretical.Foundations.FiniteTest.AllConstraint
import Theoretical.Foundations.FiniteTest.TraceSlack
import Theoretical.Foundations.FiniteTest.FactorTerms
import Theoretical.Foundations.FiniteTest.TableWitness

/-! # Assembling a single real solution from a projection table -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {T : Graph} {real : Bool} {z t : ℚ}

theorem compile_witness (hd : 0 < d) (hz : 0 ≤ z) {P : Table (Fin T.n) d}
    (hp : Fits (field real) T.G.Adj z P) (hs : (t:ℝ) ≤ score P) :
    ZeroExists (formula real T d z t) := by
  obtain ⟨r,hr⟩ := margin_exists hp.proj hd hs
  obtain ⟨L,hL⟩ := edge_factors hp (by exact_mod_cast hz)
  refine ⟨pack T d P L r,(check_formula _ _ _ _ _ _).mpr ?_⟩
  simp only [productAt,table_unpack,factor_unpack,slack_unpack]
  exact ⟨hr,fun a => ⟨hp.proj a,hp.coeff a⟩,hL⟩

end BoundaryDomains.FiniteTest
