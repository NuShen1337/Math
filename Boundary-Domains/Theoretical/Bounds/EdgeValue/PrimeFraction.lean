import Statement.Bounds.EdgeValue.TailData

/-! # Writing a positive local scalar with a positive integral numerator -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem positive_fraction (hp : p.Prime) (hx : 0 < x) (hz : localAt p x) :
    ∃ n k : ℕ, 0 < n ∧ x = (n:ℝ)/p^k := by
  obtain ⟨k,a,ha⟩ := hz
  have hh : 0 < p := hp.pos
  have hu : 0 < (a:ℝ) := ha ▸ show 0 < x*(p:ℝ)^k by positivity
  have hv : 0 < a := by exact_mod_cast hu
  refine ⟨a.toNat,k,by omega,(eq_div_iff (by positivity)).mpr ?_⟩
  rw [ha]
  exact_mod_cast (show a = (a.toNat : ℤ) by omega)

theorem prime_value (hp : p.Prime) (hn : 0 < n) (k : ℕ) :
    padicValRat p ((n : ℚ)/p^k) = (padicValNat p n : ℤ) - k := by
  have : Fact p.Prime := ⟨hp⟩
  have hh := hp.pos
  rw [padicValRat.div (by positivity) (by positivity),padicValRat.pow,
    padicValRat.self hp.one_lt,mul_one,padicValRat.of_nat]

end BoundaryDomains.Bounds.Capacity
