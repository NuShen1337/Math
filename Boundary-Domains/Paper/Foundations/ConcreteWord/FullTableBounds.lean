import Paper.Foundations.ConcreteWord.GeometricMultiplicity
import Paper.Foundations.GroupProgram.RankCharges

/-! # Rank and kernel bounds on the actual local groups -/

noncomputable section
namespace BoundaryDomains.RootTable

open Forms RankCost LocalRepair Matrix Module
open scoped Matrix Matrix.Norms.L2Operator

variable {p d : ℕ}

/-- A full table has at least 242 labels for every prime in the construction. -/
theorem table_floor_le [NeZero p] (hb : 46080^2 ≤ p) (J R : ℕ) :
    242 * J * R / Fintype.card (LocalTable p) ≤ J * R := by
  have hN : 242 ≤ Fintype.card (LocalTable p) := by
    rw [table_count]
    exact le_trans (by omega : 242 ≤ p) (Nat.le_self_pow (by decide : 140 ≠ 0) p)
  have hn : 0 < Fintype.card (LocalTable p) := by omega
  have hv : 242 * J * R ≤ Fintype.card (LocalTable p) * (J * R) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ hN
  exact (Nat.div_le_div_right hv).trans_eq (Nat.mul_div_cancel_left _ hn)

variable [Fact p.Prime] [NeZero d] {ι : Type*} {T U V : LocalTable p → (Sq d)ˣ}

/-- The common root labels are the only compatibility data. The uniform
repair works even if the matrix assigned to the identity is unspecified. -/
theorem full_table_expansion (hb : 46080^2 ≤ p)
    (ht : joinsAt (left p) (right p) T U) (hu : joinsAt (left p) (right p) U V)
    (hv : joinsAt (left p) (right p) V T) {D : ι → Sq d}
    (hd : Alphabet T U V D) (w : List ι) (hw : 1 ≤ w.length) :
    ExpansionBound (w.map D).prod (242 * wordConstant w.length * (mass T+mass U+mass V) /
      Fintype.card (LocalTable p)) := by
  have hg : 2 ≤ Fintype.card (LocalTable p) := by
    rw [table_count]
    exact le_trans (by omega : 2 ≤ p) (Nat.le_self_pow (by decide : 140 ≠ 0) p)
  exact (central_pair (p := p)).uniform_expansion (Fact.out : p.Prime) root_count hb
    ht hu hv (letter p) forty_generators mark_count.le hg hd w hw

/-- I 19.3, including all field conjugates. The proof uses the actual
table size to get both bounds from the same uniform repair. -/
theorem full_table_kernel (hb : 46080^2 ≤ p)
    (ht : joinsAt (left p) (right p) T U) (hu : joinsAt (left p) (right p) U V)
    (hv : joinsAt (left p) (right p) V T) {D : ι → Sq d}
    (hd : Alphabet T U V D) (w : List ι) (hw : 1 ≤ w.length)
    (σ : ℂ ≃+* ℂ) {a : ℂ} (ha : 3/2 ≤ ‖a‖) :
    let R := mass T + mass U + mass V
    let M := shifted a (σ.toRingHom.mapMatrix (w.map D).prod)
    (finrank ℂ M.mulVecLin.ker : ℝ) ≤
      wordConstant w.length * min (R:ℝ) (242*R/Fintype.card (LocalTable p)) := by
  intro R M
  have h₁ := full_table_expansion hb ht hu hv hd w hw σ a ha
  change d ≤ M.rank + 242 * wordConstant w.length * R / Fintype.card (LocalTable p) at h₁
  have h₂ : M.rank + finrank ℂ M.mulVecLin.ker = d := by
    simpa [Matrix.rank] using M.mulVecLin.finrank_range_add_finrank_ker
  have h₃ := Nat.le_of_add_le_add_left (h₂.le.trans h₁)
  exact multiplicity_min Fintype.card_pos (h₃.trans (table_floor_le hb _ _)) h₃

/-- Forward and inverse words use the same signed alphabet, the same
table errors and the same assignment. Only the comparison matrix is unitary. -/
theorem full_table_charges (hb : 46080^2 ≤ p)
    (ht : joinsAt (left p) (right p) T U) (hu : joinsAt (left p) (right p) U V)
    (hv : joinsAt (left p) (right p) V T) {D : ι → (Sq d)ˣ}
    (hd : Alphabet T U V (fun i => (D i).val)) (w : List ι) (hw : 1 ≤ w.length)
    {Z : Sq d} (hz : Z ∈ unitary (Sq d)) :
    let R := mass T + mass U + mass V
    let W := (w.map fun i => (D i).val).prod
    d ≤ (quartic Z).rank + 2*(Z-W).rank + 2*wordConstant w.length*R ∧
    (d:ℝ) ≤ (quartic Z).rank + 2*((Z-W).rank:ℝ) +
      484*(wordConstant w.length:ℝ)/Fintype.card (LocalTable p)*R := by
  intro R W
  have h₁ := full_table_expansion hb ht hu hv hd w hw
  have h₂ := full_table_expansion hb ht hu hv hd.inverse w.reverse
    (by simpa only [List.length_reverse] using hw)
  rw [List.length_reverse] at h₂
  have h := rank_charge hz (word_inverse D w) h₁ h₂
  refine ⟨h.trans (Nat.add_le_add_left ?_ _), drop_floor Fintype.card_pos h⟩
  rw [mul_assoc 2 (wordConstant w.length) R]
  exact Nat.mul_le_mul_left 2 (table_floor_le hb _ _)

end BoundaryDomains.RootTable
