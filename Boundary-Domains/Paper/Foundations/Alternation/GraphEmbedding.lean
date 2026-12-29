import Theoretical.Foundations.Alternation.Opening
import Theoretical.Foundations.Alternation.BooleanSize
import Theoretical.Foundations.Alternation.Transfer

/-! # Volume I, Theorem 2.1. Exact signed-graph embedding at every order -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

theorem exact_embedding (X : SimpleGraph (Fin n)) :
    Fintype.card (Slot n) = 2*n + Nat.clog 2 n + 2 ∧ Acyclic (rules n) ∧
      (∀ x, (recognizer X).eval x = output X x) ∧ (recognizer X).size ≤ n*(9*n+8)+1 ∧
      output X (fun _ => false) = false ∧ output X (fun _ => true) = false ∧
      (encoded X).indepNum = X.indepNum ∧
      (∀ F, quantumNumber F (encoded X) = quantumNumber F X) ∧
      ∀ F d, optimum F (encoded X).Adj d 0 = optimum F X.Adj d 0 := by
  obtain ⟨f,π,_⟩ := retract X
  exact ⟨slot_count n,acyclic n,circuit_correct X,circuit_size X,
    (endpoint_bits X).1,(endpoint_bits X).2,three_parameters π f⟩

theorem table_embedding (X : SimpleGraph (Fin n)) :
    ∃ (f : Fin n → Blocks X) (π : Blocks X → Fin n),
      Function.LeftInverse π f ∧ (∀ B, B.val.1 = start X (π B)) ∧
      (∀ F d (P : Table (Fin n) d), Fits F X.Adj 0 P →
        Fits F (encoded X).Adj 0 (foldTable f P) ∧ totalRank (foldTable f P) = totalRank P) ∧
      (∀ F d (P : Table (Blocks X) d), Fits F (encoded X).Adj 0 P →
        Fits F X.Adj 0 (foldTable π P) ∧ totalRank (foldTable π P) = totalRank P) ∧
      (∀ F d t (P : Fin t → Table (Fin n) d), Measurements F X P →
        Measurements F (encoded X) (fun s => foldTable f (P s))) ∧
      ∀ F d t (P : Fin t → Table (Blocks X) d), Measurements F (encoded X) P →
        Measurements F X (fun s => foldTable π (P s)) := by
  obtain ⟨f,π,hi,hπ,_⟩ := retract X
  exact ⟨f,π,hi,hπ,fun _ _ _ h => ⟨push_fits f h,push_rank f h⟩,
    fun _ _ _ h => ⟨push_fits π h,push_rank π h⟩,
    fun _ _ _ _ => push_measurements f,fun _ _ _ _ => push_measurements π⟩

end BoundaryDomains.Flips
