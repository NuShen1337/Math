import Theoretical.Foundations.HomInput.CanonicalMatrix
import Theoretical.Foundations.HomInput.NameCases

/-! # Computable names in both numberings including the empty input -/

noncomputable section
namespace BoundaryDomains.HomInput

open Effective Flips Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V W U : Type} {d n k : ℕ} {Y : Graph}

theorem canonical :
    ∃ c : Graph → ℕ, Run Zero c ∧ ∀ T, (c T).unpair.1 = T.n ∧
      (c T).unpair.2 < 2^(T.n*T.n) ∧ ¬diagonal (c T) ∧
      (∀ i < T.n, ∀ j < T.n, entry (c T) i j ↔ T.edge i j) ∧
      ∀ n, decode n (c T) = T := by
  obtain ⟨m,hm,hr⟩ := ordinary_bits
  refine ⟨_,(Run.id.order.npair hm),fun T => ?_⟩
  change (Nat.pair T.n (m T)).unpair.1 = T.n ∧ _
  let k := Nat.pair T.n (m T)
  have hn : k.unpair.1 = T.n := by simp [k]
  have hf : ∀ i < T.n, ∀ j < T.n, entry k i j ↔ T.edge i j := by
    simpa only [entry,k,Nat.unpair_pair] using (hr T).2
  have hd : ¬diagonal k := by
    rintro ⟨i,hi,h⟩
    rw [hn] at hi
    obtain ⟨_,_,hh⟩ := (hf i hi i hi).mp h
    exact hh.ne rfl
  refine ⟨hn,by simpa only [Nat.unpair_pair] using (hr T).1,hd,hf,?_⟩
  intro n
  change decode n k = T
  rw [decode,ite_eq_right hd,Graph.same]
  refine ⟨hn,?_⟩
  intro i hi j hj
  have h₁ : i < T.n := hi.trans_eq hn
  have h₂ : j < T.n := hj.trans_eq hn
  rw [Graph.edges hi hj]
  change (_ ≠ _ ∧ (entry k i j ∨ entry k j i)) ↔ _
  rw [hf i h₁ j h₂,hf j h₂ i h₁,Graph.edges h₁ h₂,Graph.edges h₂ h₁]
  constructor
  · exact fun h => h.2.elim id SimpleGraph.Adj.symm
  · intro h
    exact ⟨fun e => h.ne (Fin.ext (congrArg (@Fin.val (symmetricPart k).n) e)),.inl h⟩

open Attained

theorem graph_languages :
    ManyOne (maps oddThree) oddInput ∧ ManyOne oddInput (maps oddThree) ∧
    ManyOne (maps fiveCycle) cycleInput ∧ ManyOne cycleInput (maps fiveCycle) := by
  obtain ⟨f,hf,hs⟩ := canonical
  have he (T : Graph) (n : ℕ) := (hs T).2.2.2.2 n
  exact ⟨⟨_,hf,fun T => by rw [named_odd,he]⟩,⟨_,read_code _,named_odd⟩,
    ⟨_,hf,fun T => by rw [named_cycle,he]⟩,⟨_,read_code _,named_cycle⟩⟩

end BoundaryDomains.HomInput
