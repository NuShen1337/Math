import Statement.Inverse.Programs.FactorData
import Theoretical.Inverse.Orders.Scalar
import Theoretical.Foundations.Coefficients.FieldArithmetic

/-! # One real scalar as a Gram matrix over the required field -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Module
open scoped Matrix ComplexOrder

variable {d k m n r : ℕ} {F : Coeff} {A B X : Square d} {u v : Fin d → ℂ} {a : ℂ}

theorem copies_pos (F : Coeff) : 0 < copies F := by cases F <;> decide

theorem complex_scalar (ha : 0 ≤ a) :
    ∃ L : Square 1, (∀ i j, Coeff.real.admits (L i j)) ∧ Lᴴ * L = a • (1 : Square 1) := by
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp ha
  let x := (Real.sqrt a.re : ℂ)
  have hx : x*x = a := by
    unfold x
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt hr]
    exact Complex.ext rfl hi
  refine ⟨Matrix.of fun _ _ => x,fun _ _ => Complex.ofReal_im _,?_⟩
  ext i j
  simp [Matrix.mul_apply,Subsingleton.elim i j,show star x = x by simp [x],hx]

theorem gaussian_scalar {s : ℚ} (hs : 0 ≤ s) :
    ∃ L : Square 2, (∀ i j, Coeff.gaussian.admits (L i j)) ∧ Lᴴ * L = (s:ℂ) • (1 : Square 2) := by
  obtain ⟨a,b,c,d,rfl⟩ := rational_four_squares hs
  let u := (a:ℂ) + (b:ℂ)*Complex.I
  let v := (c:ℂ) + (d:ℂ)*Complex.I
  have hu : Coeff.gaussian.admits u := ⟨a,b,rfl⟩
  have hv : Coeff.gaussian.admits v := ⟨c,d,rfl⟩
  have he : star u * u + star v * v = ((a^2+b^2+c^2+d^2:ℚ):ℂ) := by
    apply Complex.ext <;> simp [u,v,sq] <;> ring
  refine ⟨!![u, -star v; v, star u],?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact hu
    · exact Coeff.neg (Coeff.conj hv)
    · exact hv
    · exact Coeff.conj hu
  · rw [← he]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_succ, -Complex.star_def] <;> ring

theorem rational_scalar {s : ℚ} (hs : 0 ≤ s) :
    ∃ L : Square 4, (∀ i j, Coeff.rational.admits (L i j)) ∧ Lᴴ * L = (s:ℂ) • (1 : Square 4) := by
  obtain ⟨L,_,hl⟩ := quaternion_block hs
  refine ⟨L.map (Rat.cast : ℚ → ℂ),fun i j => ⟨L i j,rfl⟩,?_⟩
  ext i j
  have h := congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun hl i) j)
  simpa [Matrix.mul_apply,one_apply,apply_ite] using h

theorem length_block (hf : F.admits a) (ha : 0 ≤ a) :
    ∃ L : Square (copies F), (∀ i j, F.admits (L i j)) ∧ Lᴴ * L = a • (1 : Square (copies F)) := by
  cases F with
  | real => exact complex_scalar ha
  | complex =>
    obtain ⟨L,_,he⟩ := complex_scalar ha
    exact ⟨L,fun _ _ => trivial,he⟩
  | rational =>
    obtain ⟨s,rfl⟩ := hf
    have h : 0 ≤ s := by exact_mod_cast (Complex.nonneg_iff.mp ha).1
    exact rational_scalar h
  | gaussian =>
    obtain ⟨s,b,rfl⟩ := hf
    obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp ha
    have hz : b = 0 := by
      simp at hi
      exact_mod_cast hi.symm
    subst b
    simp at hr ⊢
    exact gaussian_scalar hr

end BoundaryDomains.Factor
