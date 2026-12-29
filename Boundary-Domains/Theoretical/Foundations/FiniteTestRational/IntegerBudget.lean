import Theoretical.Foundations.FiniteTestRational.VerifiedInteger
import Theoretical.Foundations.FiniteTestRational.CommonInteger
import Theoretical.Foundations.FiniteTestRational.BoxedArrays
import Statement.Foundations.FiniteTestRational.ArrayCheck

/-! # Exhausting the numerator box at one physical order and one denominator -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem available_iff (real : Bool) (T : Graph) {b p q : ℕ} {t : ℚ}
    (hd : 0 < d) (hq : 0 < q) :
    available real ((T,d,p,q,t),b) ↔
    ∃ P : Table (Fin T.n) d, Common b P ∧
      Fits (subfield real) T.G.Adj ((p:ℝ)/q) P ∧ (t:ℝ) ≤ score P := by
  constructor
  · rintro ⟨hb,r,_,s,_,h⟩
    have hv : verified real T.G.Adj b p q t (arrayAt T.n d b r s) := h
    exact ⟨_,common_of_array _ hb,(verified_iff _ hd hb hq).mp hv⟩
  · rintro ⟨P,hb,hf⟩
    obtain ⟨U,rfl⟩ := array_of_common hb
    have hv := (verified_iff U hd hb.1 hq).mpr hf
    obtain ⟨r,hr,s,hs,he⟩ := arrays_complete U (verified_box hb.1 hv)
    refine ⟨hb.1,r,hr,s,hs,?_⟩
    change verified real T.G.Adj b p q t (arrayAt T.n d b r s)
    rwa [he]

end BoundaryDomains.FiniteTest
