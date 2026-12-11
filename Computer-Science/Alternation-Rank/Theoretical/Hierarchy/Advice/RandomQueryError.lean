import Theoretical.Machines.BitOracle.BitOracleThreeVotes
import Theoretical.Hierarchy.Advice.RandomQueryModel
import Theoretical.Hierarchy.Advice.RawParityAdviceModel

namespace NPOracle.RandomQuery

open Turing StateTransition Polynomial SATQueryCertificate RawSATBatch

noncomputable section

variable (G : Generator) (p q : Polynomial Nat)

open BinaryResidue BitOracleRepeat

private theorem sum_indicator {Ω : Type} [Fintype Ω] (f : Ω → Prop) :
    (∑ t, indicator (f t) (1 : Nat)) = eventCount Ω f := by
  classical
  unfold indicator eventCount
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]

private theorem slices {A B : Type} [Fintype A] [Fintype B] (f : A → B → Prop) :
    eventCount (A × B) (fun t => f t.1 t.2) = ∑ a, eventCount B (f a) := by
  rw [← sum_indicator,Fintype.sum_prod_type]
  simp only [sum_indicator]

theorem split_reserved {k cap : Nat} (h : k ≤ cap) (tape : Transcript cap) :
    ∃ rest : List Bool, List.ofFn tape = List.ofFn (padCoinPrefix h tape) ++ rest := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  let e := Fin.appendEquiv (α := Bool) k n
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective tape
  have same : padCoinPrefix h (e (a,b)) = a := by
    funext i
    exact Fin.append_left a b i
  rw [same]
  exact ⟨List.ofFn b,List.ofFn_fin_append a b⟩

theorem prefix_bound {k cap : Nat} (h : k ≤ cap) (bad : Transcript k → Prop) (b : Nat)
    (err : b * eventCount (Transcript k) bad ≤ Fintype.card (Transcript k)) :
    b * eventCount (Transcript cap) (fun tape => bad (padCoinPrefix h tape)) ≤ Fintype.card (Transcript cap) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  let e := Fin.appendEquiv (α := Bool) k n
  let sub := e.subtypeEquiv (p := fun x => bad x.1) (q := fun tape => bad (padCoinPrefix h tape)) (by
    intro x
    have same : padCoinPrefix h (e x) = x.1 := by
      funext i
      exact Fin.append_left x.1 x.2 i
    rw [same])
  rw [eventCount_card,Nat.card_congr sub.symm,← eventCount_card,← Fintype.card_congr e,Fintype.card_prod]
  rw [slices (fun a (_ : Transcript n) => bad a)]
  have each (a : Transcript k) : eventCount (Transcript n) (fun _ => bad a) =
      indicator (bad a) 1 * Fintype.card (Transcript n) := by
    by_cases ha : bad a <;> simp [eventCount,indicator,ha]
  simp_rw [each]
  rw [← Finset.sum_mul,sum_indicator,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ err

/-- Condition on the first tape. The second error estimate applies to
the actual query selected there, regardless of its length. -/
theorem joint_error {A B : Type} [Fintype A] [Fintype B]
    (target : A → Bool) (out : A → B → Bool) (truth : Bool)
    (outer : 3 * eventCount A (fun a => target a ≠ truth) ≤ Fintype.card A)
    (inner : ∀ a, 24 * eventCount B (fun b => out a b ≠ target a) ≤ Fintype.card B) :
    8 * eventCount (A × B) (fun t => out t.1 t.2 ≠ truth) ≤ 3 * Fintype.card (A × B) := by
  have row (a : A) : 24 * eventCount B (fun b => out a b ≠ truth) ≤
      24 * indicator (target a ≠ truth) 1 * Fintype.card B + Fintype.card B := by
    by_cases h : target a = truth
    · simpa [indicator,h] using inner a
    · have small : eventCount B (fun b => out a b ≠ truth) ≤ Fintype.card B := by
        simpa [eventCount] using eventCount_mono (P := fun b => out a b ≠ truth)
          (Q := fun _ : B => True) (fun _ _ => trivial)
      simp only [indicator,ite_eq_left h]
      omega
  have full := Finset.sum_le_sum (s := Finset.univ) (fun a _ => row a)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    sum_indicator,Finset.sum_const,Finset.card_univ,smul_eq_mul] at full
  have scale := Nat.mul_le_mul_right (Fintype.card B) outer
  rw [slices (fun a b => out a b ≠ truth),Fintype.card_prod]
  simp only [Nat.mul_assoc] at full scale
  omega

end

end NPOracle.RandomQuery
