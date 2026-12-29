import Statement.Inverse.CounterCode.CertIndex

/-! # Summing a test on integer coordinates over its finite grid -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ}
  {w w' : List Action}

open Payment Effective
variable {C : Contest} {L : ℕ → Contest}

theorem grid_sum (f : ℕ → ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, f i j) =
      ∑ a : Fin n × Fin n, f a.1.val a.2.val := by
  rw [Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, f i j)]
  apply sum_congr rfl
  intro i _
  exact (Fin.sum_univ_eq_sum_range (f i.val) n).symm

theorem crosses_fin (C : Contest) (a : Fin C.labels × Fin C.labels) :
    crosses C a.1.val a.2.val ↔ a∈C.game.cross := by
  constructor
  · rintro ⟨b,hb,h₁,h₂⟩
    rwa [← Prod.ext (Fin.ext h₁) (Fin.ext h₂)]
  intro h
  exact ⟨a,h,rfl,rfl⟩

end BoundaryDomains.Counter
