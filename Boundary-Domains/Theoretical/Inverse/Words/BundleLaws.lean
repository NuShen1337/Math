import Theoretical.Inverse.EffectiveOrder.IndexSums
import Statement.Inverse.Shortening.BundleData
import Theoretical.Inverse.Averages.GateEval
import Statement.Inverse.Shortening.ChainData

/-! # Summing local residuals over disjoint lists -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem sum_finite_list {A : Type} [AddCommMonoid A] (f : V → A) (L : List V) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i] := by
  have h := List.map_ofFn (f := L.get) (g := f)
  rw [List.ofFn_get] at h
  rw [h,List.sum_ofFn]
  rfl

theorem defects_numerator (R : List (Gate V)) (t : ℝ) (X : Table V d) :
    defects R t X = numerator (gateList R) t X := by
  exact sum_finite_list (fun g : Gate V => badCount (eval X g.term) t) R

theorem defects_append (L M : List (Gate V)) (t : ℝ) (X : Table V d) :
    defects (L++M) t X = defects L t X + defects M t X := by
  simp [defects]

theorem defects_flat (L : List I) (R : I → List (Gate V)) (t : ℝ) (X : Table V d) :
    defects (L.flatMap R) t X = (L.map fun i => defects (R i) t X).sum := by
  induction L with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,defects_append,ih,List.map_cons,List.sum_cons]

theorem restrict_feasible (P : I → Network V) {Y : Table (Bundle P) d} (hy : Feasible F Y)
    (i : I) : Feasible F (restrict P Y i) := by
  exact fun a => hy ⟨i,a⟩

theorem together_feasible {P : I → Network V} {Y : ∀ i, Table (P i).Aux d}
    (hy : ∀ i, Feasible F (Y i)) : Feasible F (together (P := P) Y) := by
  exact fun a => hy a.1 a.2

theorem private_wire (P : I → Network V) (X : Table V d) (Y : Table (Bundle P) d)
    (i : I) (a : V ⊕ (P i).Aux) :
    joined X Y (privateWire P i a) = joined X (restrict P Y i) a := by
  cases a <;> rfl

theorem private_output (P : I → Network V) (X : Table V d) (Y : Table (Bundle P) d)
    (i : I) :
    (privateAtom P i).read (joined X Y) = (P i).output X (restrict P Y i) := by
  exact rename_atom _ (private_wire P X Y i) _

theorem private_charge (P : I → Network V) (X : Table V d) (Y : Table (Bundle P) d)
    (t : ℝ) (i : I) :
    defects (relabel P i) t (joined X Y) = (P i).charge X (restrict P Y i) t := by
  exact rename_rows _ (private_wire P X Y i) _ _

theorem bundle_charge [Fintype I] [IndexOrder I] (P : I → Network V) (X : Table V d)
    (Y : Table (Bundle P) d) (t : ℝ) :
    defects (aggregate P) t (joined X Y) = ∑ i, (P i).charge X (restrict P Y i) t := by
  rw [aggregate,defects_flat,sum_indices]
  exact Finset.sum_congr rfl fun i _ => private_charge P X Y t i

theorem bundle_length [Fintype I] [IndexOrder I] (P : I → Network V) :
    (aggregate P).length = ∑ i, (P i).rows.length := by
  simp [aggregate,List.length_flatMap,relabel,sum_indices]

end BoundaryDomains.Short
