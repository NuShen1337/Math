import Theoretical.Foundations.Alternation.QuantumNumber
import Theoretical.Foundations.Tables.Edge

/-! # Independent rows and the orthogonal sum of measurement columns -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {F : Coeff} {t d : ℕ}

theorem deterministic_rows (F : Coeff) (G : SimpleGraph V) :
    G.indepNum ∈ quantumSizes F G := by
  obtain ⟨s,hs⟩ := G.exists_isNIndepSet_indepNum
  let e : Fin G.indepNum ≃ s := (Fintype.equivFinOfCardEq
    (show Fintype.card s = G.indepNum by simpa using hs.card_eq)).symm
  let f : Fin G.indepNum → V := fun i => (e i).val
  have hi : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let P : Fin G.indepNum → Table V 1 := fun i v => if v = f i then 1 else 0
  refine ⟨1,one_pos,P,⟨?_,?_,?_,?_,?_⟩⟩
  · intro i v
    unfold P
    split
    · exact projection_one _
    · exact projection_zero _
  · intro i v a b
    unfold P
    split
    · exact admits_one_matrix F a b
    · exact F.zero
  · intro i
    simp [P]
  · intro i u v huv
    by_cases h : u = f i
    · subst u
      simp [P,Ne.symm huv]
    · simp [P,h]
  intro i j hij u v huv
  have hn := hi.ne hij
  have ha : ¬G.Adj (f i) (f j) := hs.1 (e i).property (e j).property hn
  by_cases h : u = f i
  · by_cases k : v = f j
    · subst u v
      exact (huv.elim hn ha).elim
    · simp [P,k]
  · simp [P,h]

theorem Measurements.columns {P : Fin t → Table V d} (hp : Measurements F G P) :
    let Q := fun v => ∑ i, P i v
    Fits F G.Adj 0 Q ∧ totalRank Q = t*d := by
  have ho (v : V) (i : Fin t) (_ : i ∈ univ) (j : Fin t) (_ : j ∈ univ) (hij : i ≠ j) :
      P i v * P j v = 0 := hp.cross i j hij v v (Or.inl rfl)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact fun v => family_projection (P := fun i => P i v)
      (fun i _ => hp.proj i v) (ho v)
  · exact fun v => family_entries (P := fun i => P i v) (fun i => hp.coeff i v) _
  · intro u v huv
    suffices h : (∑ i, P i u) * (∑ j, P j v) = 0 by simp [h]
    apply family_cross (P := fun i => P i u) (Q := fun j => P j v)
    intro i _ j _
    by_cases h : i = j
    · subst j
      exact hp.disjoint i u v huv.ne
    exact hp.cross i j h u v (Or.inr huv)
  have hr (i : Fin t) : ∑ v, (P i v).rank = d := by
    rw [← family_rank (P := P i) (s := univ) (fun u _ => hp.proj i u)
      (fun u _ v _ => hp.disjoint i u v),hp.row i]
    simp
  unfold totalRank
  calc
    _ = ∑ v, ∑ i, (P i v).rank := sum_congr rfl fun v _ =>
      family_rank (P := fun i => P i v) (fun i _ => hp.proj i v) (ho v)
    _ = ∑ i, ∑ v, (P i v).rank := sum_comm
    _ = _ := by simp [hr]

end BoundaryDomains.Flips
