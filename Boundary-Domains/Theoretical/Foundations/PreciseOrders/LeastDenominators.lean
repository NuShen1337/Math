import Theoretical.Foundations.RankObstruction.Integral

/-! # Integer clearing and the least denominator of a Gaussian rational matrix -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Filter Topology Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ENat

variable {V : Type*} {E : V → V → Prop} {d b c : ℕ}
variable {z ε t : ℝ} {P Q : Square d} {F : Coeff}

theorem clear_fraction (q : ℚ) {n : ℕ} (h : q.den ∣ n) :
    ∃ a : ℤ, (n:ℂ)*(q:ℂ) = (a:ℂ) := by
  obtain ⟨m,rfl⟩ := h
  refine ⟨q.num * (m:ℤ),?_⟩
  have hh := congrArg (fun t : ℚ => (t:ℂ)) (Rat.mul_den_eq_num q)
  push_cast at hh ⊢
  rw [← hh]
  ring

theorem least_denominator (h : ∀ i j, Coeff.gaussian.admits (P i j)) :
    ∃ b : ℕ, IsLeast {n : ℕ | 0 < n ∧ ∃ A : Block GaussianInt d d,
      A.map GaussianInt.toComplex = (n:ℂ) • P} b := by
  have hq (i j : Fin d) : ∃ a b : ℚ, P i j = (a:ℂ) + (b:ℂ)*Complex.I := h i j
  choose a b he using hq
  let f (u : Fin d × Fin d) := (a u.1 u.2).den * (b u.1 u.2).den
  let n := ∏ u, f u
  have hn : 0 < n := prod_pos fun _ _ => Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)
  have hf (i j : Fin d) : (a i j).den * (b i j).den ∣ n :=
    Finset.dvd_prod_of_mem f (mem_univ (i,j))
  have hx (i j : Fin d) : ∃ v : GaussianInt, GaussianInt.toComplex v = (n:ℂ) * P i j := by
    obtain ⟨s,hs⟩ := clear_fraction (a i j) (dvd_of_mul_right_dvd (hf i j))
    obtain ⟨t,ht⟩ := clear_fraction (b i j) (dvd_of_mul_left_dvd (hf i j))
    refine ⟨⟨s,t⟩,?_⟩
    rw [he,mul_add,← mul_assoc,hs,ht]
    simp [GaussianInt.toComplex_def']
  choose A hA using hx
  have hm : (Matrix.of A).map GaussianInt.toComplex = (n:ℂ) • P := by
    ext i j
    exact hA i j
  let s := {k : ℕ | 0 < k ∧ ∃ A : Block GaussianInt d d,
    A.map GaussianInt.toComplex = (k:ℂ) • P}
  have hs : s.Nonempty := ⟨n,hn,_,hm⟩
  exact ⟨sInf s,Nat.sInf_mem hs,fun _ h => Nat.sInf_le h⟩

end BoundaryDomains.OrderAudit
