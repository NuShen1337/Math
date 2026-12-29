import Statement.Foundations.WindowSearch.MarginData
import Theoretical.Foundations.Oracle.BasicRaw

/-! # Partial selection on the actual input and output codes -/

noncomputable section
namespace BoundaryDomains.Effective

open FiniteTest
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B]

theorem Computes.partial_select {r : A × B → Prop} (hr : Computes Zero r) :
    ∃ f : ℕ →. ℕ, Partrec f ∧ ∀ i,
      ((f i).Dom ↔ ∃ b, r (read i,b)) ∧ ∀ j ∈ f i, r (read i,read j) := by
  obtain ⟨F,hF,he⟩ := hr
  have iff (i j : ℕ) : F (Nat.pair i j) = 0 ↔ r (read i,read j) := by
    have hread : (read (Nat.pair i j) : A × B) = (read i,read j) := by
      change (read (Nat.pair i j).unpair.1,read (Nat.pair i j).unpair.2) = _
      simp only [Nat.unpair_pair]
    have h : F (Nat.pair i j) = flag r (read i,read j) :=
      (he _).trans (congrArg _ hread)
    simp [h,flag]
  let test := fun i j => Part.some (if F (Nat.pair i j) = 0 then true else false)
  refine ⟨fun i => Nat.rfind (test i),?_,fun i => ⟨?_,?_⟩⟩
  · have hz : Primrec fun x : ℕ => if x = 0 then true else false :=
      Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const true) (.const false)
    apply Partrec.rfind
    exact hz.to_comp.comp (hF.computable.comp (Primrec₂.natPair.comp
      Primrec.fst Primrec.snd).to_comp)
  · refine (Nat.rfind_dom (p := test i)).trans ?_
    simp only [test,Part.some_dom,Part.mem_some_iff]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨read j,(iff i j).mp (by simpa using hj)⟩
    · rintro ⟨b,hb⟩
      obtain ⟨j,rfl⟩ := Alphabet.onto b
      exact ⟨j,by simp [(iff i j).mpr hb]⟩
  · intro j hj
    have ht : true ∈ test i j := Nat.rfind_spec hj
    exact (iff i j).mp (by simpa [test] using ht)

end BoundaryDomains.Effective
