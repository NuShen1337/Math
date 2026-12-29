import Statement.Inverse.EffectiveSharp.LocalEdges
import Theoretical.Inverse.GraphScore.SimpleEdges

/-! # The local edge test agrees with the existential reader specification -/

namespace BoundaryDomains.Compiler.SharpCode

open Reader

variable {R K : Type}

theorem arm_owner (D : Layout R K) {r s : R} {a : NewAnswer} {x : Reader.Vertex}
    (h : arm s a = D.atReader r x) : s = r := by
  rcases D.classify r x with ⟨_,_,e⟩|⟨_,_,e⟩
  · rw [e] at h
    contradiction
  · exact congrArg Prod.fst (Sum.inr.inj (h.trans e))

theorem rail_owner (D : Layout R K) {r : R} {k : K} {i : Axis} {x : Reader.Vertex}
    (h : rail k i = D.atReader r x) : k = D.host r := by
  rcases D.classify r x with ⟨_,_,e⟩|⟨_,_,e⟩
  · exact congrArg Prod.fst (Sum.inl.inj (h.trans e))
  · rw [e] at h
    contradiction

theorem rail_edge (D : Layout R K) (k l : K) (i j : Axis) :
    D.edge (rail k i) (rail l j) ↔ k = l ∧ i ≠ j := by
  constructor
  · intro h
    have hk : k = l := by
      rcases h with ⟨s,a,b,_,ha,hb⟩|⟨r,a,b,_,ha,hb⟩
      · exact (congrArg Prod.fst (Sum.inl.inj ha)).trans
          (congrArg Prod.fst (Sum.inl.inj hb)).symm
      · exact (rail_owner D ha).trans (rail_owner D hb).symm
    refine ⟨hk,?_⟩
    intro e
    rw [hk,e] at h
    exact D.no_loop _ h
  · rintro ⟨rfl,h⟩
    exact Or.inl ⟨k,i,j,h,rfl,rfl⟩

variable [DecidableEq R] [DecidableEq K]

set_option synthInstance.maxSize 2048 in
theorem through_eq (D : Layout R K) (r : R) (x y : Site R K) :
    through D r x y = true ↔
      ∃ i j, x = D.atReader r i ∧ y = D.atReader r j ∧ Reader.edge i j := by
  unfold through
  rw [decide_eq_true_eq]
  simp only [readerBit,decide_eq_true_eq]

theorem through_sound (D : Layout R K) (r : R) (x y : Site R K)
    (h : through D r x y = true) : D.edge x y := by
  obtain ⟨i,j,hx,hy,e⟩ := (through_eq D r x y).mp h
  exact Or.inr ⟨r,i,j,e,hx,hy⟩

theorem inside_eq (D : Layout R K) (x y : Site R K) :
    inside D x y = true ↔ D.edge x y := by
  rcases x with ⟨k,i⟩|⟨r,a⟩
  · rcases y with ⟨l,j⟩|⟨r,a⟩
    · rw [inside,decide_eq_true_eq]
      exact (rail_edge D k l i j).symm
    · refine ⟨through_sound D r _ _,?_⟩
      rintro (⟨_,_,_,_,_,h⟩|⟨s,x,y,e,hx,hy⟩)
      · contradiction
      · have h := arm_owner D hy
        subst s
        exact (through_eq D r _ _).mpr ⟨x,y,hx,hy,e⟩
  · refine ⟨through_sound D r _ _,?_⟩
    rintro (⟨_,_,_,_,h,_⟩|⟨s,x,z,e,hx,hz⟩)
    · contradiction
    · have h := arm_owner D hx
      subst s
      exact (through_eq D r _ _).mpr ⟨x,z,hx,hz,e⟩

theorem blocked_eq (S : Tests R K) (x y : Control R K) :
    blocked S x y = true ↔ ∃ u, y = testSite u ∧ S.ban u x := by
  rcases y with ⟨_|u,i⟩|⟨r,a⟩ <;> simp [blocked,testSite,rail]

theorem control_eq (S : Tests R K) (x y : Control R K) :
    controlBit S x y = true ↔ S.control x y := by
  simp only [controlBit,Bool.or_eq_true,inside_eq,blocked_eq,Tests.control]

theorem data_eq (u v : K) (x : Control R K) :
    dataBit u v x = true ↔ x = testSite u ∨ ∃ i ≠ 0, x = rail (some v) i := by
  simp [dataBit]

end BoundaryDomains.Compiler.SharpCode
