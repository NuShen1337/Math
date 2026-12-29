import Theoretical.Foundations.FiniteTestRational.CommonClear

/-! # Clearing all rational real and imaginary entries at once -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem common_multiple [Fintype W] (q : W → ℚ) :
    ∃ b : ℕ, 0 < b ∧ ∀ i, ∃ n : ℤ, (b:ℂ) * q i = n := by
  let b := ∏ i, (q i).den
  refine ⟨b,Finset.prod_pos (fun i _ => Rat.den_pos _),?_⟩
  intro i
  obtain ⟨n,hn⟩ : (q i).den ∣ b := dvd_prod_of_mem (fun i => (q i).den) (mem_univ i)
  refine ⟨(q i).num * (n:ℤ),?_⟩
  have he := congrArg (fun a : ℚ => (a:ℂ)) (Rat.mul_den_eq_num (q i))
  push_cast at he
  rw [hn]
  push_cast
  rw [← he]
  ring

theorem common_exists [Fintype V] {P : Table V d} {real : Bool} {E : V → V → Prop}
    (h : Fits (subfield real) E z P) : ∃ b, Common b P := by
  have hc (v : V) (i j : Fin d) :
      ∃ a b : ℚ, P v i j = (a:ℂ) + (b:ℂ)*Complex.I := by
    cases real with
    | false => exact h.coeff v i j
    | true =>
      obtain ⟨a,ha⟩ := h.coeff v i j
      exact ⟨a,0,by simpa⟩
  choose r s hq using hc
  let f (p : V × Fin d × Fin d × Bool) :=
    if p.2.2.2 then r p.1 p.2.1 p.2.2.1 else s p.1 p.2.1 p.2.2.1
  obtain ⟨b,hb,hu⟩ := common_multiple f
  refine ⟨b,hb,fun v i j => ?_⟩
  obtain ⟨x,hx⟩ := hu (v,i,j,true)
  obtain ⟨y,hy⟩ := hu (v,i,j,false)
  change (b:ℂ) * (r v i j:ℂ) = x at hx
  change (b:ℂ) * (s v i j:ℂ) = y at hy
  exact ⟨⟨x,y⟩,by rw [GaussianInt.toComplex_def',← hx,← hy,hq];ring⟩

end BoundaryDomains.FiniteTest
