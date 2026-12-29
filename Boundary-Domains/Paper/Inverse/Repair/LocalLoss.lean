import Paper.Inverse.Repair.CliqueRepair
import Theoretical.Inverse.LocalEstimates.SquareErrors

/-! # One correction for all occurrences of a scoring clique -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {P : Table Axis d} {V₀ : Forms.Frame (11*d)} {B : Square (11*d)}

open Gauge

theorem local_repair (h : Fits F (fun i j : Axis => i ≠ j) z P) (hz : 10*z < 1) :
    ∃ Q : Table Axis d, Clique Q ∧ (∑ i, Q i) = 1 ∧
      ∀ a : Allowance, Covers a d z (d - totalRank P) → ∀ i, Near a 21 (Q i) (P i) := by
  obtain ⟨Q,hq,hf,he⟩ := fill_clique h hz 0
  refine ⟨Q,hq,hf,fun a ha i => ?_⟩
  obtain ⟨R,hr,hc,hn⟩ := he i
  have hs := ha.op (l := 20) (W := Q i - P i - R) (by norm_num; exact hn)
  have ht := hs.add (ha.insert hr (by omega))
  rw [sub_add_cancel] at ht
  exact ht

theorem reindex_repair {I : Type} [Fintype I] (e : Axis ≃ I) {P : Table I d}
    (h : Fits F (fun i j : I => i ≠ j) z P) (hz : 10*z < 1) :
    totalRank P ≤ d ∧ ∃ Q : Table I d, Clique Q ∧ (∑ i, Q i) = 1 ∧
      ∀ a : Allowance, Covers a d z (d - totalRank P) → ∀ i, Near a 21 (Q i) (P i) := by
  have hf : Fits F (fun i j : Axis => i ≠ j) z (P ∘ e) :=
    ⟨fun _ => h.proj _,fun _ => h.coeff _,fun i j hn => h.edge _ _ (e.injective.ne hn)⟩
  have he : totalRank (P ∘ e) = totalRank P := e.sum_comp (fun i => (P i).rank)
  obtain ⟨Q,hq,ht,hs⟩ := local_repair hf hz
  refine ⟨he.ge.trans (clique_cap hf hz),Q ∘ e.symm,
    ⟨fun _ => hq.proj _,fun _ _ hn => hq.orth _ _ (e.symm.injective.ne hn)⟩,
    (e.symm.sum_comp Q).trans ht,fun a ha i => ?_⟩
  rw [he] at hs
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hs a ha (e.symm i)

end BoundaryDomains.Compiler
