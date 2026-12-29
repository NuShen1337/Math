import Theoretical.Foundations.RefineOffset.SiteReadback
import Theoretical.Foundations.Correction.ExposedEdge
import Theoretical.Foundations.EffectiveGraphs.LabelEquivalences

/-! # Agreement of the arithmetic edge test with the correction graph -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

open Reader

variable {k n : ℕ}

theorem records_port (x : Correction.Occ k n) (j : Fin k) (v : Vertex) :
    records k n (numberOccurrences k n x).val (readerPort j.val v) ↔
      Correction.label x = Correction.atPair j v := by
  rw [← port_eq]
  exact records_at x _

theorem joinsSites_iff (x y : Correction.Occ k n) :
    joinsSites k n (numberOccurrences k n x).val (numberOccurrences k n y).val ↔
      Correction.tests (Correction.label x) (Correction.label y) := by
  constructor
  · rintro (⟨u,hu,v,hv,hn,hx,hy⟩|⟨a,ha,p,q,he,hx,hy⟩)
    · let i : Fin (k+1) := ⟨u,Nat.lt_succ_of_le hu⟩
      let j : Fin (k+1) := ⟨v,Nat.lt_succ_of_le hv⟩
      exact Or.inl ⟨i,j,fun e => hn (congrArg Fin.val e),
        (records_at x (.inl i)).mp hx,(records_at y (.inl j)).mp hy⟩
    · exact Or.inr ⟨⟨a,ha⟩,p,q,he,
        (records_port x ⟨a,ha⟩ p).mp hx,(records_port y ⟨a,ha⟩ q).mp hy⟩
  · rintro (⟨i,j,hn,hx,hy⟩|⟨a,p,q,he,hx,hy⟩)
    · exact Or.inl ⟨i.val,Nat.le_of_lt_succ i.isLt,j.val,Nat.le_of_lt_succ j.isLt,
        fun e => hn (Fin.ext e),(records_at x _).mpr hx,(records_at y _).mpr hy⟩
    · exact Or.inr ⟨a.val,a.isLt,p,q,he,(records_port x a p).mpr hx,
        (records_port y a q).mpr hy⟩

theorem numbered_reader_adj (i j : Fin (occurrenceCount k n)) :
    (joinsSites k n i.val j.val ∨ joinsSites k n j.val i.val) ↔
      (readerGraph k n).G.Adj i j := by
  obtain ⟨x,rfl⟩ := (numberOccurrences k n).surjective i
  obtain ⟨y,rfl⟩ := (numberOccurrences k n).surjective j
  unfold readerGraph
  rw [label_adj,Correction.graph_iff,joinsSites_iff,joinsSites_iff]

end BoundaryDomains.Effective
