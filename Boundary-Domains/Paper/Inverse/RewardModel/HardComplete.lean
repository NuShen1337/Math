import Theoretical.Inverse.RewardModel.ReadCell
import Theoretical.Inverse.RewardModel.RepeatTable

/-! # Simultaneous satisfaction of all the instructions in a perfect branch -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem perfect_slot [NeZero n] {f : Fin n → Square d} (h : Perfect G f) :
    G.failed (slotProjection d (0 : Fin n)) (cycleStep d n) (Residual.reflect (bank f)) = 0 := by
  let P := slotProjection d (0 : Fin n)
  have hs : (∑ j ∈ (range n).erase 0, (P*(cycleStep d n)^j*P).rank) = 0 :=
    sum_eq_zero fun j hj => by rw [show P*(cycleStep d n)^j*P = 0 from no_shift d hj,rank_zero]
  have hc (a : Fin n × Fin n) (ha : f a.1*f a.2 = 0) :
      (place (0 : Fin n) (f a.1) * place 0 (f a.2)).rank = 0 := by
    rw [place_mul,ha,place_zero,rank_zero]
  simp only [Game.failed,read_cell h.proj]
  rw [hs,sum_eq_zero (fun i _ => by rw [(place_proj _ (h.proj i)).idem,sub_self,rank_zero]),
    sum_eq_zero (fun j _ => by rw [place_sum,h.complete j,place_unit,sub_self,rank_zero]),
    sum_eq_zero (fun a ha => hc a (h.within a ha)),
    sum_eq_zero (fun a ha => hc a (h.across a ha))]
  rfl

theorem perfect_orders (hn : 0 < n) {f : Fin n → Square d} (h : Perfect G f)
    (m : ℕ) (hm : d*n ∣ m) :
    ∃ P Z V : Square m, Registers .complex P Z V ∧ G.failed P Z V = 0 ∧ P.rank*n=m := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨k,hk⟩ := hm
  rw [hk,mul_right_comm d]
  have hx := h.multiple k
  exact ⟨_,_,_,canonical hx.proj (fun _ _ _ => trivial),perfect_slot hx,by rw [slot_rank]⟩

end BoundaryDomains.Payment
