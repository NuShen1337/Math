import Theoretical.Bounds.SchurArithmetic.ProductTally
import Theoretical.Bounds.SchurArithmetic.SumTally

/-! # The ten exact field operations of a nonzero pivot -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

theorem work_values (M : Data V) (k i j : V) (hp : M.1 k k ≠ 0) :
    let a := M.1 i k
    let b := M.2 i k
    let c := M.1 k j
    let d := M.2 k j
    (work M k i j).map Trial.value =
      [a*c,b*d,a*d,b*c,a*c-b*d,a*d+b*c,(a*c-b*d)/M.1 k k,(a*d+b*c)/M.1 k k,
        (step M k).1 i j,(step M k).2 i j] := by
  simp only [work,step,hp,↓reduceIte,List.map_cons,List.map_nil,rawMul,rawDiv,rawSub,
    rawAdd,of_apply]

theorem work_profile {B : ℕ} (hb : ∀ i j, width (M.1 i j) ≤ B ∧ width (M.2 i j) ≤ B)
    (hp : M.1 k k ≠ 0) (i j : V) :
    List.Forall₂ Fits (work M k i j) (stageBits B) := by
  have h₂ : B+B ≤ 2*B := by omega
  have h₄ : B+B+(B+B)+1 ≤ 4*B+1 := by omega
  have h₅ : B+B+(B+B)+1+B ≤ 5*B+1 := by omega
  have h₆ : B+(B+B+(B+B)+1+B)+1 ≤ 6*B+2 := by omega
  obtain ⟨ha,hb'⟩ := hb i k
  obtain ⟨hc,hd⟩ := hb k j
  have hac := raw_product ha hc
  have hbd := raw_product hb' hd
  have had := raw_product ha hd
  have hbc := raw_product hb' hc
  have hu := raw_difference (fits_width hac) (fits_width hbd)
  have hv := raw_sum (fits_width had) (fits_width hbc)
  have hr := raw_quotient (fits_width hu) (hb k k).1 hp
  have hs := raw_quotient (fits_width hv) (hb k k).1 hp
  have h₁ := raw_difference (hb i j).1 (fits_width hr)
  have h₀ := raw_difference (hb i j).2 (fits_width hs)
  simp only [work,hp,↓reduceIte,stageBits,List.forall₂_cons]
  exact ⟨fits_mono hac h₂,fits_mono hbd h₂,fits_mono had h₂,fits_mono hbc h₂,
    fits_mono hu h₄,fits_mono hv h₄,fits_mono hr h₅,fits_mono hs h₅,
    fits_mono h₁ h₆,fits_mono h₀ h₆,List.Forall₂.nil⟩

theorem profile_bound {ts : List Trial} {bs : List ℕ} {B : ℕ} (h : List.Forall₂ Fits ts bs)
    (hb : ∀ b ∈ bs, b ≤ B) : ∀ t ∈ ts, Fits t B := by
  induction h with
  | nil => simp
  | cons ht _ ih =>
    intro t hmem
    rcases List.mem_cons.mp hmem with rfl|hm
    · exact fits_mono ht (hb _ (by simp))
    · exact ih (fun b h => hb b (List.mem_cons_of_mem _ h)) t hm

theorem work_fits {B : ℕ} (hb : ∀ i j, width (M.1 i j) ≤ B ∧ width (M.2 i j) ≤ B)
    {t : Trial} (ht : t ∈ work M k i j) : Fits t (6*B+2) := by
  by_cases hp : M.1 k k = 0
  · simp [work,hp] at ht
  refine profile_bound (work_profile hb hp i j) ?_ t ht
  intro b h
  simp only [stageBits,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

end BoundaryDomains.Bounds.Schur
