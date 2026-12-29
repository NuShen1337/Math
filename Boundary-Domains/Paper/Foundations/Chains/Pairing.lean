import Theoretical.Foundations.Chains.Independent
import Paper.Foundations.Alternation.GraphEmbedding
import Statement.Foundations.Alternation.GameTable

/-! # Volume I, Proposition 1.1. Transcript chains and flip blocks -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {R : Signs ι}

theorem attained_count (hr : Acyclic R) (g : Word ι → Bool) :
    IsGreatest (counts R g) (2*(conflict R g).indepNum + delta g) := by
  refine ⟨maximum_chain _ _,?_⟩
  rintro _ ⟨l,hl,rfl⟩
  obtain ⟨L,hL,ha,he⟩ := compress g (g (fun _ => false)) l (fun _ => true)
  have hc := List.Pairwise.sublist hL (append_top ((realizable_iff _ _).mp hl))
  obtain ⟨B,hB,_,hh⟩ := pair_changes hr hc ha
  rw [he,hh]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (count_bound hB)) _

theorem pairing (hr : Acyclic R) (g : Word ι → Bool) :
    alternation R g = 2*(conflict R g).indepNum + delta g :=
  (attained_count hr g).csSup_eq

theorem classical_clock (X : SimpleGraph (Fin n)) :
    alternation (rules n) (output X) = 2*X.indepNum := by
  have he := (exact_embedding X).2.2.2.2.2.2.1
  change (conflict (rules n) (output X)).indepNum = _ at he
  rw [pairing (acyclic n),he,delta,(endpoint_bits X).1,(endpoint_bits X).2]
  simp

end BoundaryDomains.Flips
