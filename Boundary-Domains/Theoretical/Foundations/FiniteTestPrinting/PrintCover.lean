import Theoretical.Foundations.FiniteTestIncidence.LocalControlCover
import Theoretical.Foundations.FiniteTestPrinting.BlockTest
import Statement.Foundations.FiniteTestPrinting.BlockNumbers

/-! # Every vertex is represented before repeated names are removed -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

theorem packed_bound {n m t s : ℕ} (ht : t < n) (hs : s < m) :
    t + n * s < m * n := by
  rw [mul_comm m n]
  exact (Nat.add_lt_add_right ht _).trans_le
    (by simpa only [Nat.mul_succ,add_comm] using Nat.mul_le_mul_left n hs)

variable [Fintype I] [Fintype W] (C : BlockInput A V J W) (r : I → Row W)

theorem pack_letter (z : Address r) (j : ℕ) :
    letterAt r (((Fintype.equivFin (Address r)) z).val + Fintype.card (Address r)*j) = z := by
  apply (Fintype.equivFin (Address r)).injective
  rw [letterAt,Equiv.apply_symm_apply,Fin.ext_iff]
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Fin.isLt _)]

omit [Fintype I] [Fintype W] in
theorem BlockInput.pack (a : A) (j : J a) (m : ℕ) :
    C.read a (((C.index a) j).val + Fintype.card (J a)*m) = j := by
  apply (C.index a).injective
  rw [read,Equiv.apply_symm_apply,Fin.ext_iff]
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Fin.isLt _)]

theorem vertex_cover (a : A) :
    Function.Surjective (fun i : Fin (capacity r (J a)) => C.vertex r a i.val) := by
  intro v
  obtain ⟨j,w,z,rfl⟩ := every_vertex (C.plan a) r v
  let i := (C.index a) j
  let m := Fintype.card (J a)
  let t := (Fintype.equivFin (Address r)) z
  let n := Fintype.card (Address r)
  let k := i.val + m*w.val
  refine ⟨⟨t.val+n*k,packed_bound t.isLt (packed_bound i.isLt w.isLt)⟩,?_⟩
  have hb := Nat.zero_lt_of_lt t.isLt
  have hj := Nat.zero_lt_of_lt i.isLt
  have hu : (t.val+n*k) / n = k := by
    rw [Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt t.isLt,zero_add]
  have hv : k / m = w.val := by
    unfold k
    rw [Nat.add_mul_div_left _ _ hj,Nat.div_eq_of_lt i.isLt,zero_add]
  have hw : shade I (J a) w.val = w := Fin.ext (Nat.mod_eq_of_lt w.isLt)
  change C.vertex r a (t.val+n*k) = _
  unfold BlockInput.vertex
  change Template.location _ _ (C.read a ((t.val+n*k) / n))
    (shade I (J a) (((t.val+n*k) / n) / m)) (letterAt r (t.val+n*k)) = _
  rw [hu,hv,hw,show C.read a k = j from C.pack a j w.val,
    show letterAt r (t.val+n*k) = z from pack_letter r z k]

end BoundaryDomains.Bounded
