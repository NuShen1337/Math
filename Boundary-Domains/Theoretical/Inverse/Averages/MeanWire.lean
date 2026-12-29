import Statement.Inverse.Shortening.MeanData
import Theoretical.Inverse.Averages.GateEval

/-! # A disjoint pair of subtrees with a common input -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem pure_read (p : Duo V) (X : Table V d) (Y : Table Empty d) :
    (Network.pure p).read X Y = midpoint p X :=
  rename_pair (Y := joined X Y) Sum.inl (fun _ => rfl) p

theorem pure_charge (p : Duo V) (X : Table V d) (Y : Table Empty d) (t : ℝ) :
    (Network.pure p).charge X Y t = 0 := by
  rfl

theorem left_value (X : Table V d) (A : Table Bool d) (Y : Table W d) (Z : Table I d)
    (i : V ⊕ W) :
    joined X (extend A Y Z) (leftWire i) = joined X Y i := by
  cases i <;> rfl

theorem right_value (X : Table V d) (A : Table Bool d) (Y : Table W d) (Z : Table I d)
    (i : V ⊕ I) :
    joined X (extend A Y Z) (rightWire i) = joined X Z i := by
  cases i <;> rfl

theorem branch_read (P Q : Network V) (X : Table V d) (A : Table Bool d)
    (Y : Table P.Aux d) (Z : Table Q.Aux d) :
    (P.combine Q).read X (extend A Y Z) = half (A false) (A true) := by
  rfl

theorem branch_charge (P Q : Network V) (X : Table V d) (A : Table Bool d)
    (Y : Table P.Aux d) (Z : Table Q.Aux d) (t : ℝ) :
    (P.combine Q).charge X (extend A Y Z) t =
      badCount (localError (half (A false) (A true)) (P.read X Y) (Q.read X Z)) t +
        (P.charge X Y t + Q.charge X Z t) := by
  let T := joined X (extend A Y Z)
  let f : V ⊕ P.Aux → V ⊕ (Bool ⊕ P.Aux ⊕ Q.Aux) := leftWire
  let g : V ⊕ Q.Aux → V ⊕ (Bool ⊕ P.Aux ⊕ Q.Aux) := rightWire
  have h : ∀ i, T (f i) = joined X Y i := left_value X A Y Z
  have h' : ∀ i, T (g i) = joined X Z i := right_value X A Y Z
  let R := Gate.mean newPair (liftPair f P.result) (liftPair g Q.result)
  have he : eval T R.term =
      localError (half (A false) (A true)) (P.read X Y) (Q.read X Z) := by
    unfold R
    rw [mean_value,rename_pair f h,rename_pair g h']
    rfl
  change defects (R :: (P.rows.map (Gate.rename f) ++ Q.rows.map (Gate.rename g))) t T = _
  rw [show defects (R :: (P.rows.map (Gate.rename f) ++ Q.rows.map (Gate.rename g))) t T =
    badCount (eval T R.term) t + (defects (P.rows.map (Gate.rename f)) t T +
      defects (Q.rows.map (Gate.rename g)) t T) by simp [defects]]
  rw [he,rename_rows f h,rename_rows g h']
  rfl

theorem branch_decompose (P Q : Network V) (T : Table (P.combine Q).Aux d) :
    ∃ (A : Table Bool d) (Y : Table P.Aux d) (Z : Table Q.Aux d), T = extend A Y Z := by
  change Table (Bool ⊕ P.Aux ⊕ Q.Aux) d at T
  refine ⟨fun b => T (.inl b),fun y => T (.inr (.inl y)),fun z => T (.inr (.inr z)),?_⟩
  funext i
  rcases i with b | (y|z) <;> rfl

theorem tree_size (r : Tree V) :
    r.network.rows.length = r.count ∧ Fintype.card r.network.Aux = 2*r.count := by
  induction r with
  | leaf p =>
    exact ⟨rfl,Fintype.card_empty⟩
  | node l r hl hr =>
    rw [Tree.network,Tree.count]
    constructor
    · simp only [Network.combine,List.length_cons,List.length_append,List.length_map,hl,hr]
      omega
    · change Fintype.card (Bool ⊕ l.network.Aux ⊕ r.network.Aux) = _
      rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_bool,hl.2,hr.2]
      omega

end BoundaryDomains.Short
