import Theoretical.Inverse.CommonKernel.SlotChoices

/-! # Forward calibration routes and their strict order before a pin -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

theorem base_member (a : Probe L) : anchor L ∈ keep a := by
  rcases a with p|(t|j) <;> simp [keep]

theorem routes (a : Probe L) {i : Location L} (hi : i ∈ keep a) (he : i ≠ anchor L) :
    prev a i ∈ keep a ∧ height a i = height a (prev a i) + 1 ∧
    src (through a i) = prev a i ∧ dst (through a i) = i ∧
    ∀ r, pin a = some r → depth (through a i) < depth r := by
  rcases a with p|(t|j)
  · simp only [keep,Finset.mem_insert,Finset.mem_singleton,he,false_or] at hi
    rcases hi with rfl|rfl
    all_goals
      norm_num [keep,prev,height,through,pin,rear,front,primary,depth,src,dst,anchor,hub,pos]
  · simp only [keep,Finset.mem_insert,Finset.mem_singleton,he,false_or] at hi
    rcases hi with rfl|rfl|rfl
    all_goals
      norm_num [keep,prev,height,through,pin,path,rear,front,primary,depth,src,dst,anchor,hub,pos,
        ends_ne t]
  · simp only [keep,Finset.mem_insert,he,false_or,ends,Finset.mem_image] at hi
    obtain ⟨c,_,rfl⟩ := hi
    simp [prev,keep,height,through,pin,endAt,frontName,front,src,dst,anchor,pos]

theorem unique_pin (a b : Probe L) (r : Wire L) (ha : pin a = some r) (hb : pin b = some r) :
    a = b := by
  rcases a with p|(t|j) <;> rcases b with q|(s|k) <;> cases ha <;> cases hb <;> rfl

theorem covers_pin (a : Probe L) (r : Wire L) (h : pin a = some r) :
    src r ∈ keep a ∧ dst r ∈ keep a := by
  rcases a with p|(t|j)
  · cases h
    simp [rear,src,dst,keep]
  · cases h
    simp [path,src,dst,keep]
  · cases h

end BoundaryDomains.Common
