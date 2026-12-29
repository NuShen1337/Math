import Theoretical.Foundations.Coefficients.EntryAlgebra
import Statement.Foundations.Reader.JointData
import Statement.Foundations.Reader.ReaderGraph

/-! # The six questions stay over the input field -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {F : Coeff} {K A B D E U : Square d} {R : Question d}
variable {Z : Answer → Block ℂ d m}

theorem field_sign (h : ∀ a, Entries F (R a)) (c : Cell) : Entries F (sign R c) := by
  exact ((h _).add (h _)).sub ((h _).add (h _))

theorem field_shift (h : ∀ a, Entries F (Z a)) (p : Answer → Answer) :
    Entries F (shift Z p) := by
  have e (i) := (h (p i)).mul (h i).star
  exact ((e _).add (e _)).add ((e _).add (e _))

theorem field_spectral (h : Entries F K) (a : Entries F A) (s : Bool) :
    Entries F (spectral K A s) := by
  have ht : F.admits (2:ℂ)⁻¹ := Coeff.inv (by simpa using F.rational_scalar 2)
  apply Entries.smul _ ht
  apply Entries.add h
  cases s
  · exact a
  · exact a.neg

theorem field_joint (h : Entries F K) (a : Entries F A) (b : Entries F B) (i : Answer) :
    Entries F (joint K A B i) := by
  exact (field_spectral h a i.1).mul (field_spectral h b i.2)

theorem field_questions (h : Entries F K) (a : Entries F A) (b : Entries F B)
    (u : Entries F D) (v : Entries F E) (p : Prompt) (i : Answer) :
    Entries F ((questions K A B D E).answers p i) := by
  cases p
  · exact field_joint h a b i
  · exact field_joint h u v i
  · exact field_joint h (a.mul u) (b.mul v) i
  · exact field_joint h a u i
  · exact field_joint h b v i
  · exact field_joint h (a.mul b) (u.mul v) i

end BoundaryDomains.Reader
