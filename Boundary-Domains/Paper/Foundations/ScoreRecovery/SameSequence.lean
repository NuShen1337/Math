import Paper.Foundations.ScoreRecovery.TakenRows

/-! # Reading every saturating sequence without replacing it by optimizing tables -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Compiler Program Short
open scoped Matrix Matrix.Norms.L2Operator
variable {V J : Type} [Fintype J] [Fintype V] {F : Coeff} {d : ℕ} {z : ℝ}
variable (f : J → Expr V) {p : Fin (rows f).length → Row (Wires f)}

theorem read_sequence
    (h : ∀ j, ∀ {m : ℕ} (X : Table (Wires f) m), (p j).value X = eval X (shorten f j))
    {m : ℕ → ℕ} {t : ℕ → ℝ} (T : ∀ i, Table (GlobalGraph p) (m i))
    (hd : ∀ i, 0 < m i) (hf : ∀ i, Fits F (globalEdge p) (t i) (T i))
    (hz : ∀ i, 0 ≤ t i) (ht : Tendsto t atTop (𝓝 0))
    (hs : Tendsto (fun i => score (T i)) atTop (𝓝 (globalQuota p:ℝ))) :
    ∃ U : ∀ i, Wires f → Forms.Frame (m i),
      (∀ i, Feasible .complex (tuple (U i) ∘ Sum.inl : Table V (m i))) ∧
      (∀ᶠ i in atTop, (Program.numerator f (factor f*(2^107*t i)) (tuple (U i) ∘ Sum.inl):ℝ)/m i ≤
        (globalQuota p:ℝ) - score (T i)) ∧
      ∀ j, Tendsto (fun i => hsSquare (eval (tuple (U i) ∘ Sum.inl) (f j))) atTop (𝓝 0) := by
  have takeU (i : ℕ) : ∃ U : Wires f → Forms.Frame (m i),
      Feasible .complex (tuple U ∘ Sum.inl : Table V (m i)) ∧
      (t i ≤ 1/2^102 → (Program.numerator f (factor f*(2^107*t i)) (tuple U ∘ Sum.inl):ℝ)/m i ≤
        (globalQuota p:ℝ) - score (T i)) := by
    by_cases hi : t i ≤ 1/2^102
    · obtain ⟨U,hu,he⟩ := lift_read f h (hd i) (hf i) (hz i) hi
      exact ⟨U,hu,fun _ => he⟩
    · exact ⟨fun _ => 1,fun v => tuple_feasible (fun _ : Wires f => (1 : Forms.Frame (m i)))
        (Sum.inl v),fun he => False.elim (hi he)⟩
  choose U hu he using takeU
  have ha := (ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2^102))).mono he
  refine ⟨U,hu,ha,fun j => ?_⟩
  have hb : Tendsto (fun i => (factor f*(2^107*t i))^2 +
      weight (f j)^2*((globalQuota p:ℝ)-score (T i))) atTop (𝓝 0) := by
    simpa using (((ht.const_mul ((2:ℝ)^107)).const_mul (factor f)).pow 2).add
      (((tendsto_const_nhds (x := (globalQuota p:ℝ))).sub hs).const_mul (weight (f j)^2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => hs_nonneg _) ?_
  filter_upwards [ha] with i hi
  exact (eval_hs_upper f _ (hd i) (hu i) j).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hi (sq_nonneg _)) _)

end BoundaryDomains.FiniteTest
