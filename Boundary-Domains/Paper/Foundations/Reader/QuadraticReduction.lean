import Statement.Foundations.Reader.QuadraticInput
import Paper.Foundations.Reader.NativeRowList
import Paper.Inverse.EffectiveOrder.GateRecords
import Theoretical.Inverse.FieldList.FieldAverage
import Theoretical.Inverse.ImaginaryTrace.ApproximateSign

/-! # A signed sum of five quadratic terms can require ten steps -/

noncomputable section
namespace BoundaryDomains.Compiler.QuadraticInput

open Matrix Program Short
open scoped Classical Matrix.Norms.L2Operator

variable {V J : Type} (p : QuadraticInput V J) {m : ℕ} {F : Coeff} {X : Table V m}

theorem atom_is_unitary (hx : Feasible F X) (a : Atom V) :
    a.read X ∈ unitary (Square m) := by
  rw [sign_atom]
  have hu := mul_mem (signed_unitary (m:=m) (negative a)) (bare_unitary hx a)
  cases h : negative a <;> rw [h] at hu <;> simpa [Reader.flip] using hu

theorem extend_feasible (hx : Feasible F X) : Feasible F (p.extend X) := by
  apply joined_feasible hx
  intro i
  exact ⟨mul_mem (atom_is_unitary hx _) (atom_is_unitary hx _),
    (atom_entries hx _).mul (atom_entries hx _)⟩

theorem final_sum (Z : Table (V ⊕ p.Occ) m) (j : J) :
    (p.rows (.inl j)).value Z = ∑ a, Z (.inr ⟨j,a⟩) := by
  rw [rows,final]
  split
  · simp [Row.value,signedProduct,Atom.read,Atom.term,eval]
  · rename_i hn
    have he : IsEmpty (Fin (p.count j)) := ⟨fun i => hn (Nat.zero_lt_of_lt i.isLt)⟩
    rw [gateRecord_value,Fintype.sum_empty]
    change (Atom.one : Atom (V ⊕ p.Occ)).read Z + (Atom.neg .one).read Z = 0
    rw [atom_neg,add_neg_cancel]

theorem product_error (Z : Table (V ⊕ p.Occ) m) (i : p.Occ) :
    (p.rows (.inr i)).value Z = Z (.inr i) - p.term (Z ∘ Sum.inl) i := by
  rw [rows,gateRecord_value,record_value]
  simp only [rename_atom (X:=Z ∘ Sum.inl) (Y:=Z) Sum.inl (fun _ => rfl)]
  rfl

theorem extended_values (X : Table V m) :
    (∀ j, (p.rows (.inl j)).value (p.extend X) = p.value X j) ∧
    (∀ i, (p.rows (.inr i)).value (p.extend X) = 0) := by
  constructor
  · intro j
    rw [final_sum]
    rfl
  · intro i
    rw [product_error]
    exact sub_self _

variable [Fintype J]

theorem extended_charge (X : Table V m) :
    (∑ i, ((p.rows i).value (p.extend X)).rank) = ∑ j, (p.value X j).rank := by
  rw [Fintype.sum_sum_type]
  simp [(p.extended_values X).1,(p.extended_values X).2]

theorem rank_restriction (Z : Table (V ⊕ p.Occ) m) :
    ∑ j, (p.value (Z ∘ Sum.inl) j).rank ≤ ∑ i, ((p.rows i).value Z).rank := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have he : p.value (Z ∘ Sum.inl) j = (p.rows (.inl j)).value Z -
      ∑ a, (p.rows (.inr ⟨j,a⟩)).value Z := by
    simp only [value,final_sum,product_error,Finset.sum_sub_distrib,sub_sub_cancel]
  rw [he]
  exact (Moment.rank_difference _ _).trans (Nat.add_le_add_left (rank_sum_bound _ _) _)

variable [Fintype V]

theorem fixed_graph :
    let H := undirected _ (global_irrefl p.rows)
    Fintype.card (GlobalGraph p.rows) = 11 * globalQuota p.rows ∧
    (∀ d : ℕ, 0 < d →
      IsLeast {r : ℝ | ∃ X : Table V d, Feasible .complex X ∧
        r = (↑(∑ j, (p.value X j).rank) : ℝ) / d}
        ((globalQuota p.rows:ℝ) - optimum .complex H.Adj (11*d) 0)) ∧
    (∀ d, 0 < d → ∀ z : ℝ, 0 ≤ z → z ≤ 1/2^27 →
      optimum .complex H.Adj d z ≤ globalQuota p.rows) ∧
    (∀ d, 0 < d → ∀ z : ℝ, 0 ≤ z → ∀ Y : Table V d, Feasible .complex Y →
      (∀ j, ‖p.value Y j‖ ≤ z) →
      ∃ P : Table (GlobalGraph p.rows) (11*d), Fits .complex H.Adj z P ∧
        score P = globalQuota p.rows) := by
  obtain ⟨hn,he,hu,hl⟩ := graph_of_rows p.rows
  refine ⟨hn,fun d hd => ?_,hu,fun d hd z hz Y hy hyz => ?_⟩
  · have hmin := he d hd
    have hb (X : Table V d) (hx : Feasible .complex X) :
        (globalQuota p.rows:ℝ) - optimum .complex (undirected _ (global_irrefl p.rows)).Adj
          (11*d) 0 ≤ (↑(∑ j, (p.value X j).rank) : ℝ) / d :=
      hmin.2 ⟨p.extend X,p.extend_feasible hx,by rw [extended_charge]⟩
    obtain ⟨Z,hZ,hc⟩ := hmin.1
    have hx : Feasible .complex (Z ∘ Sum.inl) := fun v => hZ (.inl v)
    constructor
    · refine ⟨Z ∘ Sum.inl,hx,le_antisymm (hb _ hx) ?_⟩
      rw [hc]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (p.rank_restriction Z)) (by positivity)
    · rintro _ ⟨X,hX,rfl⟩
      exact hb X hX
  · apply hl d hd z hz _ (p.extend_feasible hy)
    rintro (j|i)
    · rw [(p.extended_values Y).1]
      exact hyz j
    · rw [(p.extended_values Y).2,norm_zero]
      exact hz

end BoundaryDomains.Compiler.QuadraticInput
