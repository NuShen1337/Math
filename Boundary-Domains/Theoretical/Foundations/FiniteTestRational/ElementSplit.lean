import Statement.Foundations.FiniteTestRational.ElementaryValue

/-! # Partitions of the products defining an elementary symmetric function -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (x : V → ℝ) (s : Finset V)

theorem elementary_zero : elementary x s 0 = 1 := by
  simp [elementary]

theorem elementary_insert [DecidableEq V] {s : Finset V} {j : V} (h : j ∉ s) (k : ℕ) :
    elementary x (insert j s) (k+1) = elementary x s (k+1) + x j * elementary x s k := by
  have hn (u : Finset V) (hu : u ∈ s.powersetCard k) : j ∉ u :=
    fun h' => h ((mem_powersetCard.mp hu).1 h')
  have hd : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert j)) := by
    rw [disjoint_left]
    rintro _ ht hu
    obtain ⟨u,_,rfl⟩ := mem_image.mp hu
    exact h ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))
  have hi : Set.InjOn (insert j) (↑(s.powersetCard k) : Set (Finset V)) := by
    intro t ht u hu he
    have e := congrArg (fun a : Finset V => a.erase j) he
    simpa only [erase_insert (hn _ ht),erase_insert (hn _ hu)] using e
  simp only [elementary,powersetCard_succ_insert h,sum_union hd,sum_image hi,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun u hu => prod_insert (hn u hu))

theorem elementary_erase [DecidableEq V] {j : V} (h : j ∈ s) (k : ℕ) :
    elementary x s (k+1) = elementary x (s.erase j) (k+1) + x j * elementary x (s.erase j) k := by
  simpa only [insert_erase h] using elementary_insert x (notMem_erase j s) k

end BoundaryDomains.FiniteTest
