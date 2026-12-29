import Theoretical.Foundations.FiniteTestPatterns.ReadSlot
import Theoretical.Foundations.FiniteTestPrinting.PrintCover

/-! # An exact bit test for the variable printed at a port -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template Effective
open FiniteTest hiding Test
open scoped Classical

variable {A W I : Type} {S : Frame A} {x y z : A → ℕ}

variable [Fintype W] [Fintype I] (p : BoundedList I W)

theorem address_parts {v n k : ℕ} (hv : v < n) :
    (v+n*k) / n = k ∧ (v+n*k) % n = v := by
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hv),Nat.div_eq_of_lt hv,
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv]
  exact ⟨rfl,rfl⟩

theorem BoundedList.same_code (w z : W) {v u : ℕ} (hv : v < p.vars) (hu : u < p.vars)
    (h : p.port w v = p.port z u) : w = z ∧ v = u := by
  have he := Nat.add_left_cancel h
  have ht := address_parts (k := ((Fintype.equivFin W) w).val) hv
  have hs := address_parts (k := ((Fintype.equivFin W) z).val) hu
  rw [he] at ht
  exact ⟨(Fintype.equivFin W).injective (Fin.ext (ht.1.symm.trans hs.1)),ht.2.symm.trans hs.2⟩

theorem BoundedList.at_wire (i : ℕ) (w : W) {v : ℕ} (hv : v < p.vars) :
    p.tape[p.address i (p.port w v)]? = some true ↔ (p.wire (p.atRow i) w).val = v := by
  have hk : p.port w v < p.width :=
    Nat.add_lt_add_left (packed_bound hv (Fin.isLt _)) _
  have hu : ¬ p.port w v < Fintype.card (Option I) := not_lt.mpr (Nat.le_add_right _ _)
  rw [p.at_cell _ hk]
  simp only [cell,ite_eq_right hu,Option.some.injEq,decide_eq_true_eq]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨rfl,he⟩ := p.same_code w z hv (Fin.isLt _) hz
    exact he.symm
  · intro he
    exact ⟨w,by rw [he];rfl⟩

end BoundaryDomains.Bounded
