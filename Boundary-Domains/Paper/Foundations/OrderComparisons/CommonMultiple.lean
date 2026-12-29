import Theoretical.Foundations.OrderComparisons.LeastClearing
import Paper.Foundations.Resources.Budget

/-! # The exact common denominator, including the empty table -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d : ℕ} {V : Type*} {P Q : Square d}

theorem common_lcm [Fintype V] {A : Table V d} {E : V → V → Prop} {z : ℝ}
    (h : Fits .rational E z A) :
    ∃ b : V → ℕ,
      (∀ v, IsLeast {n : ℕ | 0 < n ∧ ∀ i j, ∃ c : ℤ, (n:ℂ)*A v i j = (c:ℂ)} (b v)) ∧
      IsLeast {n : ℕ | Clears n A} (univ.lcm b) ∧
      (∀ n, Clears n A ↔ 0 < n ∧ univ.lcm b ∣ n) ∧
      (∀ N, (∃ n ≤ N, Clears n A) ↔ univ.lcm b ≤ N) ∧
      (IsEmpty V → univ.lcm b = 1) := by
  obtain ⟨a,ha,hc⟩ := h.clearing_denominator
  let C (v : V) := {n : ℕ | 0 < n ∧ ∀ i j, ∃ c : ℤ, (n:ℂ)*A v i j = (c:ℂ)}
  let b (v : V) := sInf (C v)
  have hb (v : V) : IsLeast (C v) (b v) :=
    ⟨Nat.sInf_mem ⟨a,ha,hc v⟩,fun _ hx => Nat.sInf_le hx⟩
  have hd : Clears (univ.lcm b) A :=
    ⟨Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (fun v _ => (hb v).1.1.ne')),
      fun v => cleared_multiple (dvd_lcm (mem_univ v)) (hb v).1.2⟩
  have hs (n : ℕ) : Clears n A ↔ 0 < n ∧ univ.lcm b ∣ n :=
    ⟨fun hn => ⟨hn.1,lcm_dvd_iff.mpr (fun v _ => least_clearing_dvd (hb v) (hn.2 v))⟩,
      fun hn => ⟨hn.1,fun v => cleared_multiple hn.2 (hd.2 v)⟩⟩
  have hmin : IsLeast {n : ℕ | Clears n A} (univ.lcm b) :=
    ⟨hd,fun n hn => Nat.le_of_dvd hn.1 ((hs n).mp hn).2⟩
  refine ⟨b,hb,hmin,hs,fun N => ?_,fun he => ?_⟩
  · exact ⟨fun ⟨_,hn,hp⟩ => (hmin.2 hp).trans hn,fun hn => ⟨_,hn,hd⟩⟩
  simp

end BoundaryDomains.OrderAudit
