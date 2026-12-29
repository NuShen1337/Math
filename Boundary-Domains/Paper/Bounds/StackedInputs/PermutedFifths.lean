import Paper.Bounds.StackedInputs.SharedLattice

/-! # A terminal lattice test can miss an intermediate congruence -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix
open scoped Classical

variable {d p r : ℕ}

theorem reciprocal_swap (p : ℕ) [hp : Fact p.Prime] :
    let T : Block ℚ 2 2 := !![0,1/(p:ℚ);(p:ℚ),0]
    T^2 = 1 ∧ inputs (T^2) p = ⊤ ∧
      (∀ x, x ∈ inputs T p ↔ (p:ℤ_[p]) ∣ x 1) ∧ inputs T p ≠ ⊤ := by
  let T : Block ℚ 2 2 := !![0,1/(p:ℚ);(p:ℚ),0]
  have h0 : p ≠ 0 := hp.out.ne_zero
  have ht : T^2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [T,sq,Matrix.mul_apply,Fin.sum_univ_two,h0]
  have hu : inputs (T^2) p = ⊤ := by
    rw [ht]
    apply top_unique
    intro x _
    refine ⟨x,?_⟩
    intro i
    fin_cases i <;> simp [readQ,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  have h (x : Fin 2 → ℤ_[p]) : x ∈ inputs T p ↔ (p:ℤ_[p]) ∣ x 1 := by
    have ha : readQ T p x 0 = (x 1:ℚ_[p])/(p:ℚ_[p]) := by
      simp [readQ,T,Matrix.mulVec,dotProduct,Fin.sum_univ_two,div_eq_mul_inv,mul_comm]
    have hb : readQ T p x 1 = (p:ℚ_[p])*(x 0:ℚ_[p]) := by
      simp [readQ,T,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨y 0,?_⟩
      have he := ha.symm.trans (hy 0)
      rw [div_eq_iff (by exact_mod_cast h0 : (p:ℚ_[p]) ≠ 0),mul_comm] at he
      apply Subtype.ext
      change (x 1:ℚ_[p]) = ((p * y 0 : ℤ_[p]):ℚ_[p])
      rw [PadicInt.coe_mul,PadicInt.coe_natCast,he]
    · rintro ⟨z,hz⟩
      refine ⟨![z,(p:ℤ_[p])*x 0],?_⟩
      intro i
      fin_cases i
      · change readQ T p x 0 = (z:ℚ_[p])
        rw [ha,hz,PadicInt.coe_mul,PadicInt.coe_natCast,
          mul_div_cancel_left₀ _ (by exact_mod_cast h0 : (p:ℚ_[p]) ≠ 0)]
      · change readQ T p x 1 = ((p*x 0:ℤ_[p]):ℚ_[p])
        rw [hb,PadicInt.coe_mul,PadicInt.coe_natCast]
  refine ⟨ht,hu,h,?_⟩
  intro he
  have h1 := (h (fun _ => 1)).mp (by rw [he]; exact AddSubgroup.mem_top _)
  have hz := map_dvd (PadicInt.toZMod (p := p)) h1
  simp at hz

end BoundaryDomains.Bounds.LocalIndex
