import Theoretical.Inverse.Orders.EveryOrder

/-! # Realizing the limiting cost with a single moving threshold

The order is exactly n even when the orders giving a near-minimum
at successive thresholds have no common multiples of reasonable size.
-/

noncomputable section
namespace BoundaryDomains.Program

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator
variable {V : Type*} {d m k : ℕ} {F : Coeff}

variable {J : Type*} [Fintype J] {L : J → Expr V} {z t : ℝ}

theorem near_price (F : Coeff) (L : J → Expr V) (hz : 0 < z) :
    ∃ d, 0 < d ∧ ∃ X : Table V d, Feasible F X ∧
      (numerator L z X:ℝ)/d < limiting F L + z := by
  have h : best F L z < limiting F L + z :=
    (best_le_limiting F L hz).trans_lt (lt_add_of_pos_right _ hz)
  obtain ⟨_,⟨d,hd,rfl⟩,he⟩ := exists_lt_of_csInf_lt
    (show {x | ∃ d, 0 < d ∧ price F L d z = x}.Nonempty from ⟨_,1,one_pos,rfl⟩) h
  obtain ⟨X,hx,hX⟩ := price_attained F L d z
  exact ⟨d,hd,X,hx,hX.trans_lt he⟩

theorem limiting_sequence (F : Coeff) (L : J → Expr V) :
    ∃ (X : ∀ n, Table V n) (t : ℕ → ℝ), (∀ n, Feasible F (X n)) ∧
      (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun n => (numerator L (t n) (X n):ℝ)/n) atTop (𝓝 (limiting F L)) := by
  obtain ⟨u,_,hp,hu⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose a ha X hx he using fun n => near_price F L (hp n)
  obtain ⟨j,b,r,Y,hj,_,_,hr,hY⟩ := slow_copy ha X hx
  have hy (n : ℕ) : Feasible F (Y n) := by
    obtain ⟨_,_,h,_⟩ := hY n
    exact h
  have ht : Tendsto (fun n => u (j n)) atTop (𝓝 0) := hu.comp hj
  have ht' : Tendsto (fun n => u (j n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun n => hp (j n)⟩
  have hb : Tendsto (fun n => limiting F L + u (j n) + (Fintype.card J:ℝ)*((r n:ℝ)/n))
      atTop (𝓝 (limiting F L)) := by
    simpa using (ht.const_add (limiting F L)).add (hr.const_mul (Fintype.card J : ℝ))
  refine ⟨Y,_,hy,fun n => hp (j n),ht,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ((varying_limit F L).comp ht') hb
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (best_le F L _ hn).trans (price_le _ _ (hy n))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨e,_,_,_,hc⟩ := hY n
    have hw := pad_rate (X:=X (j n)) (Y:=Y n) L (ha _) hn (hp (j n)).le
      (b n) (r n) e (fun f => hc f _ (hp _).le)
    exact hw.trans (add_le_add_left (he _).le _)

end BoundaryDomains.Program
