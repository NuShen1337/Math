import Theoretical.Foundations.FiniteImages.ClockImage
import Paper.Foundations.Groups.RootWord

/-! # Finite images in which the central word has prescribed growing order -/

noncomputable section
namespace BoundaryDomains.RootTable

open Forms LocalRepair

variable {p : ℕ}

theorem left_roots {G : Type} [Group G] (F : Fin 3 → LocalTable p →* G) :
    readRoots (F 1) (F 0) (F 2) = (fun a x => F a (left p x)) := by
  funext a x
  fin_cases a <;> simp [readRoots]

theorem word_of_hom {G H : Type} [Group G] [Group H] (f : G →* H)
    (F : Fin 3 → Root p → G) (w : List (Symbol p)) :
    readWord (fun i x => f (F i x)) w = f (readWord F w) := by
  unfold readWord
  rw [map_list_prod,List.map_map]
  congr 2
  funext a
  rcases a with ⟨⟨i,x⟩,b⟩
  cases b <;> simp [evaluate]

theorem finite_image (p j : ℕ) [Fact p.Prime] (hj : 0 < j) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (F : Fin 3 → LocalTable p →* G)
      (w : G), (∀ i x, F i (right p x) = F (i+1) (left p x)) ∧
        readWord (fun i x => F i (left p x)) (mainWord p) = w ∧
        w ∈ Subgroup.center G ∧ orderOf w = p^j-1 := by
  classical
  let K := GaloisField p j
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨w,hw⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Kˣ)
  obtain ⟨F,hF,hlink⟩ := realize_tables (p:=p) (clockAlphabet w)
  refine ⟨(SixRows (Carrier K))ˣ,inferInstance,inferInstance,F,scalarUnit w,hlink,
    image_main w (fun i x => F i (left p x)) hF,scalar_central w,?_⟩
  rw [scalar_order,hw,Nat.card_units]
  exact congrArg (fun n : ℕ => n-1) (GaloisField.card p j hj.ne')

theorem large_finite_image (j : ℕ) (hj : 0 < j) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (F : Fin 3 → LocalTable Order →* G)
      (w : G), (∀ i x, F i (right Order x) = F (i+1) (left Order x)) ∧
        readWord (fun i x => F i (left Order x)) (mainWord Order) = w ∧
        w ∈ Subgroup.center G ∧ orderOf w = Order^j-1 := by
  let : Fact Order.Prime := ⟨characteristic_prime⟩
  exact finite_image Order j hj

end BoundaryDomains.RootTable
