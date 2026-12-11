import Theoretical.Probability.FiniteVariation

/-! # Composable, parsimonious every-answer interfaces

The interface distinguishes ordinary sound extraction from canonicality.
`ExactCompiler` includes both inverse laws, so it preserves accepted-answer
counts, uniqueness and complete probability laws, not just existence.
Computational costs are not hidden in this semantic interface.
-/
namespace NuSeal.EveryAnswer

structure ExactCompiler {A B : Type*} (accepts : A → Prop) (legal : B → Prop) where
  forward : A → B
  extract : B → A
  complete : ∀ x, accepts x → legal (forward x)
  sound : ∀ z, legal z → accepts (extract z)
  extract_forward : ∀ x, extract (forward x) = x
  forward_extract : ∀ z, legal z → forward (extract z) = z

namespace ExactCompiler
variable {A B C : Type*} {R : A → Prop} {S : B → Prop} {T : C → Prop}

def acceptedEquiv (e : ExactCompiler R S) : {x // R x} ≃ {z // S z} where
  toFun x := ⟨e.forward x, e.complete x x.property⟩
  invFun z := ⟨e.extract z, e.sound z z.property⟩
  left_inv x := Subtype.ext (e.extract_forward x)
  right_inv z := Subtype.ext (e.forward_extract z z.property)

def compose (e : ExactCompiler R S) (f : ExactCompiler S T) : ExactCompiler R T where
  forward := f.forward ∘ e.forward
  extract := e.extract ∘ f.extract
  complete x hx := f.complete _ (e.complete x hx)
  sound z hz := e.sound _ (f.sound z hz)
  extract_forward x := by simp only [Function.comp_apply, f.extract_forward, e.extract_forward]
  forward_extract z hz := by
    simp only [Function.comp_apply]
    rw [e.forward_extract _ (f.sound z hz), f.forward_extract z hz]

theorem forward_injective (e : ExactCompiler R S) : Function.Injective e.forward :=
  Function.LeftInverse.injective e.extract_forward

theorem extract_injective_on_legal (e : ExactCompiler R S)
    {z w : B} (hz : S z) (hw : S w) (h : e.extract z = e.extract w) : z = w := by
  rw [← e.forward_extract z hz, ← e.forward_extract w hw, h]

theorem legal_iff_forward_accepted (e : ExactCompiler R S) (z : B) :
    S z ↔ ∃ x, R x ∧ e.forward x = z := by
  constructor
  · intro hz
    exact ⟨e.extract z, e.sound z hz, e.forward_extract z hz⟩
  · rintro ⟨x, hx, rfl⟩
    exact e.complete x hx

theorem exists_unique_iff (e : ExactCompiler R S) :
    (∃! z, S z) ↔ ∃! x, R x := by
  constructor
  · rintro ⟨z, hz, hu⟩
    refine ⟨e.extract z, e.sound z hz, ?_⟩
    intro x hx
    have h := hu (e.forward x) (e.complete x hx)
    have he := congrArg e.extract h
    simpa only [e.extract_forward] using he
  · rintro ⟨x, hx, hu⟩
    refine ⟨e.forward x, e.complete x hx, ?_⟩
    intro z hz
    rw [← e.forward_extract z hz, hu (e.extract z) (e.sound z hz)]

/-- Finiteness is derived even when the ambient answer type is infinite. -/
@[instance_reducible] noncomputable def legalFintype [Fintype A] (e : ExactCompiler R S) : Fintype {z // S z} := by
  classical
  exact Fintype.ofEquiv {x // R x} e.acceptedEquiv

theorem card_legal [Fintype A] [DecidablePred R] (e : ExactCompiler R S) :
    @Fintype.card {z // S z} e.legalFintype = Fintype.card {x // R x} := by
  let _ := e.legalFintype
  exact Fintype.card_congr e.acceptedEquiv.symm

/-- Uniform sampling over accepted witnesses is carried exactly to uniform
sampling over legal answers. This is not an assertion about honest KeyGen. -/
theorem uniform_transport [Fintype A] [DecidablePred R] (e : ExactCompiler R S)
    [Nonempty {x // R x}] :
    letI := e.legalFintype
    letI : Nonempty {z // S z} := ⟨e.acceptedEquiv (Classical.choice inferInstance)⟩
    (FiniteRealLaw.uniform {x // R x}).map e.acceptedEquiv =
      FiniteRealLaw.uniform {z // S z} := by
  classical
  let _ := e.legalFintype
  let _ : Nonempty {z // S z} := ⟨e.acceptedEquiv (Classical.choice inferInstance)⟩
  exact FiniteRealLaw.uniform_map_equivalence e.acceptedEquiv

/-- No statistical distance is lost by forward compilation of accepted-input
ensembles; the inverse extractor witnesses equality, not just contraction. -/
theorem tv_transport [Fintype A] [DecidablePred R] (e : ExactCompiler R S)
    (mu nu : FiniteRealLaw {x // R x}) :
    letI := e.legalFintype
    FiniteRealLaw.totalVariation (mu.map e.acceptedEquiv) (nu.map e.acceptedEquiv) =
      FiniteRealLaw.totalVariation mu nu := by
  let _ := e.legalFintype
  exact FiniteRealLaw.totalVariation_map_equiv mu nu e.acceptedEquiv

end ExactCompiler
end NuSeal.EveryAnswer
