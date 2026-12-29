import Theoretical.Foundations.HomInput.DecodeRelation

/-! # Writing an ordinary symmetric adjacency matrix for any numbered graph -/

noncomputable section
namespace BoundaryDomains.HomInput

open Effective Flips Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V W U : Type} {d n k : ℕ} {Y : Graph}

theorem represent (T : Graph) :
    ∃ b : ℕ, ∀ i < T.n, ∀ j < T.n, b.testBit (i*T.n+j) = true ↔ T.edge i j := by
  let s := (range (T.n*T.n)).filter (fun x => T.edge (x/T.n) (x%T.n))
  let b := Finset.equivBitIndices.symm s
  have he : b.bitIndices.toFinset = s := Finset.equivBitIndices.apply_symm_apply s
  refine ⟨b,fun i hi j hj => ?_⟩
  have hn : 0 < T.n := Nat.zero_lt_of_lt hi
  have hb : i*T.n+j < T.n*T.n := by
    have hh := Nat.mul_le_mul_right T.n hi
    rw [Nat.succ_mul] at hh
    omega
  rw [← Nat.mem_bitIndices,← List.mem_toFinset,he,mem_filter,mem_range,and_iff_right hb]
  rw [Nat.mul_comm i,Nat.mul_add_div hn,Nat.div_eq_of_lt hj,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hj]

theorem ordinary_bits :
    ∃ m : Graph → ℕ, Run Zero m ∧ ∀ T, m T < 2^(T.n*T.n) ∧
      ∀ i < T.n, ∀ j < T.n, (m T).testBit (i*T.n+j) = true ↔ T.edge i j := by
  have ht : Run Zero (fun x : ((Graph × ℕ) × ℕ) × ℕ => x.1.1.1) := Run.fst.left.left
  have hb : Run Zero (fun x : ((Graph × ℕ) × ℕ) × ℕ => x.1.1.2) := Run.fst.left.right
  have hi : Run Zero (fun x : ((Graph × ℕ) × ℕ) × ℕ => x.1.2) := Run.fst.right
  have hj : Run Zero (fun x : ((Graph × ℕ) × ℕ) × ℕ => x.2) := Run.snd
  have he := (hb.bit ((hi.nmul ht.order).nadd hj)).iff (ht.edge hi hj)
  obtain ⟨m,hm,hr⟩ := ((he.all_lt Run.fst.left.order).all_lt Run.fst.order).select represent
  have hl : Run Zero Graph.n := Run.id.order
  refine ⟨_,hm.nmod ((Run.const 2).npow (hl.nmul hl)),fun T => ⟨?_,fun i hi j hj => ?_⟩⟩
  · exact Nat.mod_lt _ (by positivity)
  · have hu := Nat.mul_le_mul_right T.n hi
    rw [Nat.succ_mul] at hu
    have hx : i*T.n+j < T.n*T.n := by omega
    simpa only [Nat.testBit_mod_two_pow,hx,decide_true,Bool.true_and] using hr T i hi j hj

end BoundaryDomains.HomInput
