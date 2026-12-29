import Statement.Foundations.FiniteTestCost.ArithmeticTrace

/-! # Compositional bounds for scalar operations and shared intermediate values -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {x : Trace A} {a b c : ℕ} {u v : ℝ}

theorem Budget.widen (h : Budget x a u) (hc : a ≤ b) (hv : u ≤ v) : Budget x b v :=
  ⟨h.1.trans hc,fun z hz => (h.2 z hz).trans hv⟩

theorem Budget.next {f : A → Trace B} (h : Budget x a u)
    (g : Budget (f x.result) b u) : Budget (x.next f) (a+b) u :=
  ⟨Nat.add_le_add h.1 g.1,fun z hz => hz.elim (h.2 z) (g.2 z)⟩

theorem Budget.view (h : Budget x a u) (f : A → B) : Budget (x.view f) a u :=
  h

theorem store_bound {z : GaussianInt} (h : ‖(z:ℂ)‖ ≤ u) : Budget (store z) 1 u := by
  exact ⟨le_rfl,fun y hy => (show y = z from hy).symm ▸ h⟩

theorem bit_bound (z : Bool) (u : ℝ) : Budget (bit z) 1 u :=
  ⟨le_rfl,fun _ h => h.elim⟩

theorem wires_bound {f : Fin n → Trace A} (h : ∀ i, Budget (f i) a u) :
    Budget (wires n f) (n*a) u := by
  constructor
  · exact (sum_le_sum (s := univ) fun i _ => (h i).1).trans_eq (by simp)
  · intro z hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    exact (h i).2 z hi

theorem both_bound {p q : Trace Bool} (hp : Budget p a u) (hq : Budget q b u) :
    Budget (both p q) (a+(b+1)) u :=
  hp.next (hq.next (bit_bound _ _))

end BoundaryDomains.FiniteVerify
