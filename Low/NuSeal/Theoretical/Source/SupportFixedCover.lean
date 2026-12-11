import Theoretical.Transfer.NumberedFixedCover
import Theoretical.Source.SupportRegCSPUniform

/-! Actual support instances reach the structured, fixed-dimension gap-32 cover.
All gap/repetition constants precede every circuit and runtime key. The global
FP graph constructor is supplied by the checked upstream reduction, not by a
new premise. Final cover bit-query implementation is developed separately. -/
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
noncomputable section
namespace NuSeal.Exploration.SupportFixedCover
open Complexity NandArithmetic SupportCNFBridge SupportRegCSPBridge

/-- Fix the finite alphabet numbering globally, independently of every input. -/
local instance : NumEnc DinurAlpha := NumEnc.ofFintype DinurAlpha

/-- Expose the upstream's explicit half-edge/dart numbering through the source wrapper. -/
instance vertexNumbering {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) :
    NumEnc (uniformSourceRegCSP f key).graph.V := by
  unfold uniformSourceRegCSP
  infer_instance

instance degreeNumbering {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) :
    NumEnc (uniformSourceRegCSP f key).graph.D := by
  unfold uniformSourceRegCSP
  infer_instance

def cover {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) (t : Nat) :=
  NumberedFixedCover.cover (uniformSourceRegCSP f key)
    (uniformSourceRegCSP_order_pos f key) t

/-- Exact semantics of the full support-to-cover construction. -/
theorem fixed_support_gap32 :
    ∃ t : Nat, 0<t ∧ ∀ (r k : Nat) (f : Circuit (1+r) k) (key : Fin k → Bool),
      (InSupport f key → (cover f key t).Yes) ∧
      (¬InSupport f key → (cover f key t).No) := by
  obtain ⟨gap,hgap,hno⟩ := exists_uniform_regularGap
  obtain ⟨t,ht,hcover⟩ := NumberedFixedCover.fixed_gap32 (α := DinurAlpha) gap hgap
  refine ⟨t,ht,fun r k f key => ?_⟩
  have h := hcover (uniformSourceRegCSP f key) (uniformSourceRegCSP_order_pos f key)
  exact ⟨fun hs => h.1 (uniformSourceRegCSP_complete f key hs),
    fun hn => h.2 (hno r k f key hn)⟩

/-- Rows, columns and threshold are identical across all runtime keys. -/
theorem dimensions_key_independent {r k : Nat} (f : Circuit (1+r) k)
    (key other : Fin k → Bool) (t : Nat) :
    (cover f key t).rows=(cover f other t).rows ∧
    (cover f key t).columns=(cover f other t).columns ∧
    (cover f key t).threshold=(cover f other t).threshold := by
  have hk := NumberedFixedCover.dimensions (uniformSourceRegCSP f key)
    (uniformSourceRegCSP_order_pos f key) t
  have ho := NumberedFixedCover.dimensions (uniformSourceRegCSP f other)
    (uniformSourceRegCSP_order_pos f other) t
  have hv := uniformSourceRegCSP_order_key_independent f key other
  have hd := uniformSourceRegCSP_degree f key
  have hd' := uniformSourceRegCSP_degree f other
  exact ⟨hk.1.trans (by simpa only [cover,hv,hd,hd'] using ho.1.symm),
    hk.2.1.trans (by simpa only [cover,hv,hd,hd'] using ho.2.1.symm),
    hk.2.2.trans (by simpa only [cover,hv,hd,hd'] using ho.2.2.symm)⟩

/-- One polynomial covers every emitted row, column and threshold count. -/
theorem size_polynomial (t : Nat) :
    ∃ C d : Nat, ∀ (r k : Nat) (f : Circuit (1+r) k) (key : Fin k → Bool),
      (cover f key t).rows+(cover f key t).columns+(cover f key t).threshold+1 ≤
        C*(f.gates+f.wires+k+2)^d := by
  obtain ⟨A,B,hAB⟩ := uniformSourceRegCSP_order_polynomial
  let P := (SmallPartitionSystem.points ((Fintype.card DinurAlpha)^t) 128).card
  let L := (Fintype.card DinurAlpha)^t
  let R := (Fintype.card DinurAlpha*Fintype.card DinurAlpha)^t
  let E := 2*A*degree^2
  let Q := A*degree
  refine ⟨E^t*P+Q^t*(L+R+2)+1,B*t,?_⟩
  intro r k f key
  let n := f.gates+f.wires+k+2
  have hn : 1≤n := by dsimp [n]; omega
  have hnp : 1≤n^(B*t) := Nat.one_le_pow _ _ hn
  have hq : (uniformSourceRegCSP f key).graph.order*degree ≤ Q*n^B := by
    have h := Nat.mul_le_mul_right degree (hAB r k f key)
    simpa only [Q,n,mul_assoc,mul_left_comm,mul_comm] using h
  have he : RegularConstraintGame.edgeCount (uniformSourceRegCSP f key).graph.order degree ≤
      E*n^B := by
    have h := Nat.mul_le_mul_right (2*degree) hq
    simpa only [RegularConstraintGame.edgeCount,E,Q,pow_two,mul_assoc,mul_left_comm,mul_comm] using h
  have hqp : ((uniformSourceRegCSP f key).graph.order*degree)^t ≤ Q^t*n^(B*t) := by
    simpa only [mul_pow,←pow_mul] using Nat.pow_le_pow_left hq t
  have hep : (RegularConstraintGame.edgeCount (uniformSourceRegCSP f key).graph.order degree)^t ≤
      E^t*n^(B*t) := by
    simpa only [mul_pow,←pow_mul] using Nat.pow_le_pow_left he t
  have hd := NumberedFixedCover.dimensions (uniformSourceRegCSP f key)
    (uniformSourceRegCSP_order_pos f key) t
  change (NumberedFixedCover.cover (uniformSourceRegCSP f key) _ t).rows +
    (NumberedFixedCover.cover (uniformSourceRegCSP f key) _ t).columns +
    (NumberedFixedCover.cover (uniformSourceRegCSP f key) _ t).threshold+1 ≤ _
  rw [hd.1,hd.2.1,hd.2.2,uniformSourceRegCSP_degree]
  have hp := Nat.mul_le_mul_right P hep
  have hl := Nat.mul_le_mul_right L hqp
  have hr := Nat.mul_le_mul_right R hqp
  have hk := Nat.mul_le_mul_left 2 hqp
  change _ ≤ (E^t*P+Q^t*(L+R+2)+1)*n^(B*t)
  dsimp only [P,L,R] at hp hl hr ⊢
  nlinarith

end NuSeal.Exploration.SupportFixedCover
#print axioms NuSeal.Exploration.SupportFixedCover.fixed_support_gap32
#print axioms NuSeal.Exploration.SupportFixedCover.dimensions_key_independent

#print axioms NuSeal.Exploration.SupportFixedCover.size_polynomial
