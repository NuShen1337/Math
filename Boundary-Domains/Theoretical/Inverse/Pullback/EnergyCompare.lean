import Theoretical.Inverse.Pullback.PullWord
import Theoretical.Inverse.Pullback.EnergyBound

/-! # Moving a rank error through a trace -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

variable [Algebra ℂ R]

theorem Metric.middle (m : Metric D) (h : D.Close r A B)
    (ha : Bound D a A) (hb : Bound D b B) (hab : a+b ≤ 5)
    (hx : Bound D c X) (hy : Bound D c Y) (hc : 1 ≤ c) :
    D.tr (X*A*Y) ≤ D.tr (X*B*Y) + 6*c^2*r := by
  have hg := (ha.add m hb.neg).mono m (b:=10) (by linarith)
  rw [← sub_eq_add_neg] at hg
  have h₁ := m.trace_error ((hx.mul hg).mul hy) (by simpa only [Scale.Close,mul_sub,sub_mul] using (h.left X).right Y)
  have hr : 0 ≤ r := (D.rank_nonneg _).trans h
  have ht : (c*10*c+1)/2 ≤ 6*c^2 := by nlinarith
  rw [mul_sub,sub_mul,map_sub] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_right ht hr]

theorem Metric.column {f : Bool → R} (m : Metric D) (hf : Acts D f)
    (hu : D.Close r (pull f 1) 1) (hx : Bound D c X) (hy : Bound D c (star X)) (hc : 1 ≤ c) :
    energy D X ≤ energy D (f false*X)+energy D (f true*X)+6*c^2*r := by
  have hv := m.middle hu.symm (Bound.one D) (hf.bound m (Bound.one D))
    (by norm_num) hy hx hc
  simpa only [energy,star_mul,pull,mul_add,add_mul,mul_one,map_add,mul_assoc] using hv

theorem Metric.row (m : Metric D) (hu : D.Close r (A*star A + B*star B) 1)
    (ha : Bound D 1 A) (ha' : Bound D 1 (star A))
    (hb : Bound D 1 B) (hb' : Bound D 1 (star B))
    (hx : Bound D c X) (hy : Bound D c (star X)) (hc : 1 ≤ c) :
    energy D (X*A)+energy D (X*B) ≤ energy D X + 6*c^2*r := by
  have hv := m.middle hu ((ha.mul ha').add m (hb.mul hb')) (Bound.one D)
    (by norm_num) hx hy hc
  rw [← energy_star D (X*A),← energy_star D (X*B),← energy_star D X]
  simpa only [energy,star_mul,star_star,mul_add,add_mul,mul_one,map_add,mul_assoc] using hv

end BoundaryDomains.Controller
