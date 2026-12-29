import Statement.Inverse.RewardModel.Measuring
import Theoretical.Inverse.SoftRegisters.CellWindow
import Theoretical.Inverse.SoftRegisters.OrthogonalSlots

/-! # Every rank in a successful execution is exactly zero -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem checked_slots [NeZero G.len] {f : Fin n → Square d} (hf : Measurements G f)
    (hF : ∀ i, Entries .rational (f i)) (C Y : G.cross → Square d)
    (hc : ∀ a, Entries .rational (C a)) (hy : ∀ a, Entries .rational (Y a))
    (he : ∀ a, (C a)ᴴ*C a + (Y a)ᴴ*Y a=1)
    (hx : ∀ a : G.cross, errorPair (tau n) 1 (C a) (f a.val.1*f a.val.2) = 0) :
    ∃ P Z V : Square (d*G.len), Registers .rational P Z V ∧ G.ranks P Z V=0 ∧ P.rank=d := by
  obtain ⟨W,hw,hW,hl,ht⟩ := combine_slots G (fun i => Residual.reflect (f i)) C Y
    (fun i => Residual.reflect_unitary (hf.proj i))
    (fun i => Residual.reflection_field (hF i)) he hc hy
  let P := slotProjection d (0 : Fin G.len)
  let Z := cycleStep d G.len
  let g := answersAt (n:=n) P Z W
  have hh (i : Fin n) : g i = place (0 : Fin G.len) (f i) := label_read W i (hf.proj i) (hl i)
  refine ⟨P,Z,W,⟨slot_isProjection _ _,cycle_unitary _ _,hw,
    Entries.mul (slot_field _ _ _) (slot_star_field _ _ _),cycle_field _ _ _,hW⟩,?_,slot_rank _ _⟩
  have hs (j : ℕ) (hj : j ∈ (range G.len).erase 0) : (P*Z^j*P).rank=0 := by
    rw [show P*Z^j*P=0 from no_shift d hj,rank_zero]
  have hm (i) : (g i-g i*g i).rank=0 := by
    rw [hh,(place_proj _ (hf.proj i)).idem,sub_self,rank_zero]
  have ha (j) : (P-∑ i ∈ G.answers j, g i).rank=0 := by
    simp only [hh]
    rw [place_sum,hf.complete,place_unit,show slotProjection d (0 : Fin G.len)=P by rfl,
      sub_self,rank_zero]
  have hu (a) (h : a ∈ G.inner) : (g a.1*g a.2).rank=0 := by
    rw [hh,hh,place_mul,hf.within a h,place_zero,rank_zero]
  have hv (a) (h : a ∈ G.cross) :
      (errorPair (tau n) P (G.cert P Z W a) (g a.1*g a.2)).rank=0 := by
    have hi : G.cert P Z W a=place (0 : Fin G.len) (C ⟨a,h⟩) :=
      extra_read W ⟨a,h⟩ (ht _)
    rw [hi,hh,hh,place_mul,show P=slotProjection d (0 : Fin G.len) by rfl,
      error_place _ (hx ⟨a,h⟩),rank_zero]
  exact (show (∑ j ∈ (range G.len).erase 0, (P*Z^j*P).rank) +
      ((∑ i, (g i-g i*g i).rank) + (∑ j, (P-∑ i ∈ G.answers j, g i).rank) +
        (∑ a ∈ G.inner, (g a.1*g a.2).rank) +
        ∑ a ∈ G.cross, (errorPair (tau n) P (G.cert P Z W a) (g a.1*g a.2)).rank)=0 by
    rw [sum_eq_zero hs,sum_eq_zero (fun i _ => hm i),sum_eq_zero (fun j _ => ha j),
      sum_eq_zero hu,sum_eq_zero hv]
    rfl)

end BoundaryDomains.Payment
