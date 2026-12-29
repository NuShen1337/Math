import Theoretical.Foundations.Busy.LabelPadding
import Theoretical.Foundations.Busy.BinarySize

/-! # Program maxima agree with maxima over isomorphism classes -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {F : Samples} {e n d : ℕ} {b : Aim} {T U : Graph}

theorem same_size (i : T.G ≃g U.G) : T.n = U.n := by
  simpa using Fintype.card_congr i.toEquiv

theorem same_scores (i : T.G ≃g U.G) (d : ℕ) (z : ℝ) :
    scores .complex T.G.Adj d z = scores .complex U.G.Adj d z := by
  exact iso_equal i.toEquiv (fun _ _ => i.map_rel_iff.symm) .complex d z

theorem same_strict (i : T.G ≃g U.G) : T.A = U.A := by
  simp only [Graph.A,strict,envelope,spectrum,same_scores i]

theorem same_order (i : T.G ≃g U.G) : firstOrder b T = firstOrder b U := by
  simp only [firstOrder,succeeds,same_strict i,same_size i,Graph.S,optimum,same_scores i]

theorem generated (F : Samples) (he : length e ≤ n) (hn : F.N e ≤ n) :
    F.member n (F.pad e n) := by
  exact ⟨e,he,hn,⟨RelIso.refl _⟩⟩

theorem member_order (h : F.member n T) : T.n = n := by
  obtain ⟨e,_,hn,⟨i⟩⟩ := h
  exact (same_size i).trans (F.pad_order hn)

theorem first_le_maximum (h : F.member n T) : firstOrder b T ≤ F.D b n := by
  obtain ⟨e,he,hn,⟨i⟩⟩ := h
  have hm := Finset.le_sup (f:=fun j => F.entry b j n)
    (Finset.mem_range.mpr (length_le.mp he))
  rw [same_order i]
  have hs : firstOrder b (F.pad e n) = F.entry b e n := by
    simp only [Samples.entry,hn,↓reduceIte]
  rw [hs]
  exact hm.trans (le_max_right _ _)

theorem maximum_bound (hd : 1 ≤ d)
    (h : ∀ e, length e ≤ n → F.N e ≤ n → firstOrder b (F.pad e n) ≤ d) :
    F.D b n ≤ d := by
  refine max_le hd (Finset.sup_le (fun e he => ?_))
  unfold Samples.entry
  split
  · exact h e (length_le.mpr (Finset.mem_range.mp he)) ‹_›
  · exact hd

theorem family_maximum (F : Samples) (b : Aim) (n : ℕ) :
    IsLeast {d : ℕ | 1 ≤ d ∧ ∀ T, F.member n T → firstOrder b T ≤ d} (F.D b n) := by
  exact ⟨⟨le_max_left _ _,fun _ => first_le_maximum⟩,
    fun _ h => maximum_bound h.1 (fun _ he hn => h.2 _ (generated F he hn))⟩

end BoundaryDomains.Effective
