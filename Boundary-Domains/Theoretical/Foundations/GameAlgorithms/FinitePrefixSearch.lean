import Theoretical.Foundations.GameAlgorithms.GameCodes

/-! # Searching for all witnesses up to a finite level -/

noncomputable section
namespace BoundaryDomains.Effective

open Finset Filter Topology
open scoped Classical ComplexOrder

open Saturation

variable {H : Games}

def firstWitness (f : ℕ × ℕ × ℕ → ℕ) (p : ℕ × ℕ) : Part ℕ :=
  Nat.rfind fun j => Part.some (if f (p.1,p.2,j) = 0 then true else false)

def checkThrough (f : ℕ × ℕ × ℕ → ℕ) (p : ℕ × ℕ) : Part ℕ :=
  Nat.rec (firstWitness f (p.1,0))
    (fun i acc => acc.bind fun _ => firstWitness f (p.1,i+1)) p.2

theorem firstWitness_partrec {f : ℕ × ℕ × ℕ → ℕ} (h : Computable f) :
    Partrec (firstWitness f) := by
  have hz : Primrec fun x : ℕ => if x = 0 then true else false :=
    Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const true) (.const false)
  apply Partrec.rfind
  exact hz.to_comp.comp (h.comp ((Computable.fst.comp Computable.fst).pair
    ((Computable.snd.comp Computable.fst).pair Computable.snd)))

theorem checkThrough_partrec {f : ℕ × ℕ × ℕ → ℕ} (h : Computable f) :
    Partrec (checkThrough f) := by
  have hp := firstWitness_partrec h
  refine Partrec.nat_rec (h := fun (p : ℕ × ℕ) (z : ℕ × ℕ) =>
    firstWitness f (p.1,z.1+1)) Computable.snd
      (hp.comp (Computable.fst.pair (Computable.const 0))) ?_
  exact hp.comp ((Computable.fst.comp Computable.fst).pair
    (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))

theorem firstWitness_dom (f : ℕ × ℕ × ℕ → ℕ) (e i : ℕ) :
    (firstWitness f (e,i)).Dom ↔ ∃ j, f (e,i,j) = 0 := by
  refine (Nat.rfind_dom (p := fun j =>
    Part.some (if f (e,i,j) = 0 then true else false))).trans ?_
  simp [Part.some_dom]

theorem checkThrough_dom (f : ℕ × ℕ × ℕ → ℕ) (e n : ℕ) :
    (checkThrough f (e,n)).Dom ↔ ∀ i ≤ n, ∃ j, f (e,i,j) = 0 := by
  induction n with
  | zero => simp [checkThrough,firstWitness_dom]
  | succ n ih =>
    change ((checkThrough f (e,n)).bind fun _ => firstWitness f (e,n+1)).Dom ↔ _
    rw [Part.bind_dom,exists_prop,ih,firstWitness_dom]
    constructor
    · rintro ⟨h,h'⟩ i hi
      rcases Nat.eq_or_lt_of_le hi with rfl|hl
      · exact h'
      exact h i (Nat.le_of_lt_succ hl)
    · exact fun h => ⟨fun i hi => h i (hi.trans (Nat.le_succ _)),h _ le_rfl⟩

end BoundaryDomains.Effective
