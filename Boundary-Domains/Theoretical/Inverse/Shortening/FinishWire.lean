import Statement.Inverse.Shortening.EquationData
import Theoretical.Inverse.Words.BundleLaws

/-! # Counting the root and both stages of a short equation -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem split_input (A : Table (V ⊕ I) d) :
    ∃ (X : Table V d) (Y : Table I d), A = joined X Y := by
  refine ⟨fun v => A (.inl v),fun i => A (.inr i),?_⟩
  funext i
  cases i <;> rfl

theorem split_feasible {Y : Table I d} (h : Feasible F (joined X Y)) :
    Feasible F X ∧ Feasible F Y := by
  exact ⟨fun v => h (.inl v),fun i => h (.inr i)⟩

theorem finish_charge [Fintype I] (P : Network (V ⊕ I)) (R : List (Gate (V ⊕ I)))
    (X : Table V d) (Y : Table I d) (Z : Table P.Aux d) (t : ℝ) :
    (finish P R).charge X (joined Y Z) t =
      (badCount ((2:ℂ) • P.read (joined X Y) Z) t + P.charge (joined X Y) Z t) +
        defects R t (joined X Y) := by
  let T := joined X (joined Y Z)
  have h : ∀ i : (V ⊕ I) ⊕ P.Aux, T (reassociate i) = joined (joined X Y) Z i := by
    rintro ((_ | _) | _) <;> rfl
  have g : ∀ i : V ⊕ I, T (earlier i) = joined X Y i := by rintro (_|_) <;> rfl
  change defects (((Gate.root P.result :: P.rows).map (Gate.rename reassociate)) ++
    R.map (Gate.rename earlier)) t T = _
  rw [defects_append,rename_rows reassociate h,rename_rows earlier g]
  change badCount (eval _ (Gate.root P.result).term) t + P.charge (joined X Y) Z t +
    defects R t (joined X Y) = _
  rw [root_value]
  rfl

theorem finish_size [Fintype I] (P : Network (V ⊕ I)) (R : List (Gate (V ⊕ I))) :
    (finish P R).rows.length = 1 + P.rows.length + R.length ∧
    Fintype.card (finish P R).Aux = Fintype.card I + Fintype.card P.Aux := by
  constructor
  · simp only [finish,List.length_append,List.length_map,List.length_cons]
    omega
  · exact Fintype.card_sum

end BoundaryDomains.Short
