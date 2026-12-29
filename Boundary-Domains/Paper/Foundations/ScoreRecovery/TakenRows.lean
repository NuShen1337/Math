import Paper.Foundations.FiniteDecision.ShortLimits

/-! # Recover the original variables on the same physical matrix space -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Compiler Program Short
open scoped Matrix Matrix.Norms.L2Operator
variable {V J : Type} [Fintype J] [Fintype V] {F : Coeff} {d : ℕ} {z : ℝ}
variable (f : J → Expr V) {p : Fin (rows f).length → Row (Wires f)}

omit [Fintype V] in
theorem source_count {U : Table (Wires f) d}
    (hu : Feasible .complex U) (hz : 0 ≤ z) :
    Feasible .complex (U ∘ Sum.inl : Table V d) ∧
      Program.numerator f (factor f*z) (U ∘ Sum.inl) ≤ Program.numerator (shorten f) z U := by
  obtain ⟨X,Y,rfl⟩ := split_input U
  have hx := (split_feasible hu).1
  refine ⟨hx,?_⟩
  rw [short_total f X Y hz]
  exact Finset.sum_le_sum fun j _ => short_readout f j hx _ hz

theorem lift_read
    (h : ∀ j, ∀ {m : ℕ} (X : Table (Wires f) m), (p j).value X = eval X (shorten f j))
    {T : Table (GlobalGraph p) d} (hd : 0 < d)
    (hf : Fits F (globalEdge p) z T) (hz : 0 ≤ z) (ht : z ≤ 1/2^102) :
    ∃ U : Wires f → Forms.Frame d,
      Feasible .complex (tuple U ∘ Sum.inl : Table V d) ∧
      (Program.numerator f (factor f*(2^107*z)) (tuple U ∘ Sum.inl):ℝ)/d ≤
        (globalQuota p:ℝ) - score T := by
  have ht' : ∃ A : Table (GlobalGraph p) (11*d), Fits F (globalEdge p) z A ∧ score A = score T := by
    rw [Nat.mul_comm]
    exact ⟨_,hf.amplified 11,amplify_score hf (by decide)⟩
  obtain ⟨A,ha,heq⟩ := ht'
  unfold globalEdge at ha
  obtain ⟨W,hw,-,hs⟩ := representatives hz ha
  rw [heq] at hs
  have he : Sum.elim (W ∘ Sum.inl) (W ∘ Sum.inr) = W := funext (by rintro (j|j) <;> rfl)
  rw [← he] at hw
  obtain ⟨U,hu⟩ := global_remainder (L := p) (m := d) hw hz ht
  rw [he] at hu
  obtain ⟨hx,hn⟩ := source_count f (tuple_feasible U) (show 0 ≤ 2^107*z by positivity)
  have hr : Program.numerator (shorten f) (2^107*z) (tuple U) =
      shortCount p (tuple U) (2^107*z) := by
    simp only [shortCount,h,Program.numerator]
  rw [hr] at hn
  have hc : totalRank (W ∘ globalName p) +
      11*Program.numerator f (factor f*(2^107*z)) (tuple U ∘ Sum.inl) ≤ globalQuota p * (11*d) :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _).trans ((Nat.le_add_right _ _).trans hu)
  have hc' : (totalRank (W ∘ globalName p):ℝ) +
      11*Program.numerator f (factor f*(2^107*z)) (tuple U ∘ Sum.inl) ≤ (globalQuota p:ℝ)*(11*d) := by
    exact_mod_cast hc
  refine ⟨U,hx,le_trans ?_ (sub_le_sub_left hs _)⟩
  rw [score,Nat.cast_mul,Nat.cast_ofNat]
  rw [← mul_assoc (factor f)] at hc'
  field_simp
  linarith only [hc']

end BoundaryDomains.FiniteTest
