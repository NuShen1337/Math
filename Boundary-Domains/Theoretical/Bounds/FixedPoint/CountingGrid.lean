import Statement.Bounds.FixedPoint.PreferenceGrid
import Theoretical.Bounds.Preference.FlagCount

/-! # Dominance forces the coordinate minima near the top face of the grid -/

noncomputable section
namespace BoundaryDomains.Bounds.Preference

open Finset
open scoped Classical

variable {I T : Type} {L : Type} [LinearOrder L] {u : I → T → L} {c : T → I}
  {X Y : Finset T} {C D : Finset I} {a b i j : I} {x y : T}
open Filter Topology
variable [Fintype I] {n : ℕ}

theorem priority_strict (i : I) : Function.Injective (priority (n:=n) i) := by
  intro x y h
  exact (Fintype.equivFin (Mesh I n)).injective (congrArg (fun z => (ofLex z).2) h)

theorem low_coordinate {Y : Finset (Mesh I n)} {x y : Mesh I n}
    (h : low priority Y i x) (hy : y ∈ Y) : (x.val i).val ≤ (y.val i).val := by
  exact (Prod.Lex.toLex_le_toLex'.mp (h y hy)).1

theorem near_top {X : Finset (Mesh I n)} (hd : dominant priority X C)
    (f : I → ℕ) (hf : ∀ i ∈ C, ∃ x ∈ X, (x.val i).val = f i) :
    n < (∑ i, f i)+Fintype.card I := by
  by_contra! hn
  have hb : (∑ i, (f i+1)) ≤ n := by simpa [sum_add_distrib] using hn
  have hc (i : I) : f i+1 ≤ n :=
    le_trans (single_le_sum (f:=fun j => f j+1) (fun _ _ => Nat.zero_le _) (mem_univ i)) hb
  let v : Mesh I n := ⟨fun i => ⟨f i+1,Nat.lt_succ_of_le (hc i)⟩,hb⟩
  obtain ⟨i,hi,hl⟩ := hd v
  obtain ⟨x,hx,he⟩ := hf i hi
  have ha : f i + 1 ≤ (x.val i).val := low_coordinate hl hx
  omega

theorem grid_floor [Nonempty I] (n : ℕ) (c : Mesh I n → I) :
    ∃ (X : Finset (Mesh I n)) (f : I → ℕ), X.Nonempty ∧
      (∀ i, 0 < f i → ∃ x ∈ X, c x = i) ∧
      n < (∑ i, f i)+Fintype.card I ∧ ∀ x ∈ X, ∀ i, f i ≤ (x.val i).val := by
  let o : Mesh I n := ⟨fun _ => 0,by simp⟩
  let _ : Nonempty (Mesh I n) := ⟨o⟩
  obtain ⟨X,C,hd,_,hc⟩ := balanced (priority_strict (n:=n)) c
  obtain ⟨a,ha,_⟩ := hd o
  obtain ⟨z,hz,_⟩ := mem_image.mp (show a ∈ X.image c by rw [hc]; exact ha)
  have hX : X.Nonempty := ⟨z,hz⟩
  have hs (i : I) : ∃ x ∈ X, low priority X i x := X.exists_min_image (priority i) hX
  choose p hp hl using hs
  let f (i : I) := if i ∈ C then ((p i).val i).val else 0
  refine ⟨X,f,hX,?_,near_top hd f ?_,?_⟩
  · intro i hi
    have h : i ∈ C := by by_contra h; simp [f,h] at hi
    rw [← hc] at h
    exact mem_image.mp h
  · intro i hi
    exact ⟨p i,hp i,by simp [f,hi]⟩
  intro x hx i
  unfold f
  split
  · exact low_coordinate (hl i) hx
  exact Nat.zero_le _

end BoundaryDomains.Bounds.Preference
