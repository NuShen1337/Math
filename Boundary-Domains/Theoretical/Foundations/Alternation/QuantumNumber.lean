import Theoretical.Foundations.Alternation.FiberSums

/-! # An attained maximum over complete projective measurements -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

variable [Fintype V]

theorem size_bound {P : Fin t → Table V d} (hd : 0 < d) (hp : Measurements F G P) :
    t ≤ Fintype.card V := by
  have hr (s : Fin t) : ∑ v, (P s v).rank = d := by
    rw [← family_rank (P := P s) (s := univ) (fun u _ => hp.proj s u)
      (fun u _ v _ => hp.disjoint s u v),hp.row s]
    simp
  have hc (v : V) : ∑ s, (P s v).rank ≤ d := by
    rw [← family_rank (P := fun s => P s v) (s := univ) (fun s _ => hp.proj s v)
      (fun s _ s' _ h => hp.cross s s' h v v (Or.inl rfl))]
    exact (rank_le_card_height _).trans_eq (Fintype.card_fin _)
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    t*d = ∑ s : Fin t, ∑ v, (P s v).rank := by simp [hr]
    _ = ∑ v, ∑ s, (P s v).rank := sum_comm
    _ ≤ ∑ _ : V, d := sum_le_sum fun v _ => hc v
    _ = _ := by simp

theorem quantum_maximum (F : Coeff) (G : SimpleGraph V) :
    IsGreatest (quantumSizes F G) (quantumNumber F G) := by
  have hb : BddAbove (quantumSizes F G) := by
    refine ⟨Fintype.card V,?_⟩
    rintro t ⟨d,hd,P,hp⟩
    exact size_bound hd hp
  have hn : 0 ∈ quantumSizes F G :=
    ⟨1,one_pos,Fin.elim0,⟨fun s => Fin.elim0 s,fun s => Fin.elim0 s,fun s => Fin.elim0 s,
      fun s => Fin.elim0 s,fun s => Fin.elim0 s⟩⟩
  exact ⟨Nat.sSup_mem ⟨0,hn⟩ hb, fun _ h => le_csSup hb h⟩

end BoundaryDomains.Flips
