import Statement.Inverse.CounterCode.Commands

/-! # Local changes of a counter file -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem here (s : File) (i a : ℕ) : write s i a i=a := by simp [write]

theorem away (h : j≠i) (s : File) (a : ℕ) : write s i a j=s j := by simp [write,h]

theorem back (s : File) (i : ℕ) : write s i (s i)=s := by
  funext j
  by_cases h : j=i <;> simp [write,h]

theorem replace (s : File) (i a b : ℕ) : write (write s i a) i b=write s i b := by
  funext j
  by_cases h : j=i <;> simp [write,h]

theorem interchange (h : i≠j) (s : File) (a b : ℕ) :
    write (write s i a) j b=write (write s j b) i a := by
  funext k
  by_cases e : k=i
  · subst k
    rw [away h,here,here]
  simp [write,e]

theorem Keeps.refl (r : ℕ) (s : File) : Keeps r s s := fun _ _ => rfl

theorem Keeps.trans (h : Keeps r s t) (g : Keeps r t u) : Keeps r s u :=
  fun i hi => (g i hi).trans (h i hi)

theorem Keeps.weaken (h : Keeps r s t) (hk : k ≤ r) : Keeps k s t :=
  fun _ hi => h _ (hi.trans_le hk)

theorem Keeps.written (h : Keeps r s t) (hi : r ≤ i) (x : ℕ) : Keeps r s (write t i x) :=
  fun j hj => (away (by omega : j≠i) _ _).trans (h j hj)

end BoundaryDomains.Counter
