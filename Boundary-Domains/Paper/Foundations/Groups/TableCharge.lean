import Paper.Foundations.Groups.TableWord

/-! # Rank losses for both multiplicities, with the common metric constructed in the proof -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

variable {X : Type} [Group X] {i j : X →* G} {c : X → X →* G}
variable {ρ σ τ : G →* Sq d}

open LocalRepair

variable {T U V : G → (Sq d)ˣ} {ι : Type*}

theorem occurs_inverse {H : Type} {T : H → (Sq d)ˣ} {D : (Sq d)ˣ} (ho : occurs T (D : Sq d)) :
    occurs T (D⁻¹ : (Sq d)ˣ).val := by
  obtain ⟨g,h|h⟩ := ho
  · have he : D = T g := Units.ext h
    exact ⟨g,Or.inr (by rw [he])⟩
  · have he : D = (T g)⁻¹ := Units.ext h
    exact ⟨g,Or.inl (by rw [he,inv_inv])⟩

theorem Alphabet.inverse {H : Type} {T U V : H → (Sq d)ˣ}
    {D : ι → (Sq d)ˣ} (hd : Alphabet T U V (fun a => (D a : Sq d))) :
    Alphabet T U V (fun a => ((D a)⁻¹ : (Sq d)ˣ).val) := by
  intro a
  rcases hd a with h|h|h
  · exact Or.inl (occurs_inverse h)
  · exact Or.inr (Or.inl (occurs_inverse h))
  · exact Or.inr (Or.inr (occurs_inverse h))

theorem word_inverse (D : ι → (Sq d)ˣ) (w : List ι) :
    (w.reverse.map fun a => ((D a)⁻¹ : (Sq d)ˣ).val).prod *
      (w.map fun a => (D a : Sq d)).prod = 1 := by
  induction w with
  | nil => simp
  | cons a w h =>
    rw [List.reverse_cons,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
      List.map_cons,List.prod_cons,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (D a : Sq d),
      Units.inv_mul,Matrix.mul_one,h]

variable [Fintype G] [Fintype X] [NeZero d]

theorem CentralPair.weighted_loss (hc : CentralPair i j c)
    {p m : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p^m) (hbnd : 46080^2 ≤ p)
    (ht : joinsAt i j T U) (hu : joinsAt i j U V) (hv : joinsAt i j V T)
    (hT : T 1 = 1) (hU : U 1 = 1) (hV : V 1 = 1)
    {D : ι → (Sq d)ˣ} (hd : Alphabet T U V (fun a => (D a : Sq d)))
    (w : List ι) (hw : 1 ≤ w.length) {Z : Sq d} (hZ : Z ∈ unitary (Sq d)) :
    d ≤ 2*wordConstant w.length*(mass T+mass U+mass V) +
      2*(Z-(w.map fun a => (D a : Sq d)).prod).rank + (quartic Z).rank := by
  have hW := hc.direct_expansion hp hn hbnd ht hu hv hT hU hV hd w hw
  have hV' := hc.direct_expansion hp hn hbnd ht hu hv hT hU hV hd.inverse w.reverse
    (by simpa only [List.length_reverse] using hw)
  rw [List.length_reverse] at hV'
  exact weighted_charge hZ (word_inverse D w) hW hV'

theorem CentralPair.original_loss (hc : CentralPair i j c)
    {p m : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p^m) (hbnd : 46080^2 ≤ p)
    (ht : joinsAt i j T U) (hu : joinsAt i j U V) (hv : joinsAt i j V T)
    {S : Type} [Fintype S] (s : S → G) (hs : Generates s)
    (hS : Fintype.card S ≤ 40) (hG : 2 ≤ Fintype.card G)
    {D : ι → (Sq d)ˣ} (hd : Alphabet T U V (fun a => (D a : Sq d)))
    (w : List ι) (hw : 1 ≤ w.length) (hj : 242*wordConstant w.length ≤ Fintype.card G)
    {Z : Sq d} (hZ : Z ∈ unitary (Sq d)) :
    d ≤ 2*(mass T+mass U+mass V +
      (Z-(w.map fun a => (D a : Sq d)).prod).rank + (quartic Z).rank) := by
  have hW := hc.uniform_expansion hp hn hbnd ht hu hv s hs hS hG hd w hw
  have hV' := hc.uniform_expansion hp hn hbnd ht hu hv s hs hS hG hd.inverse w.reverse
    (by simpa only [List.length_reverse] using hw)
  rw [List.length_reverse] at hV'
  exact unweighted_charge hZ (word_inverse D w) hj hW hV'

end BoundaryDomains.Forms
