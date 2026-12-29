import Theoretical.Bounds.Panel.FixedReader
import Theoretical.Bounds.Panel.PortRepeat
import Paper.Foundations.Reader.FieldExtension
import Theoretical.Foundations.Similarity.PortMap

/-! # Realizing a prescribed map without constraints on the other axes -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

theorem attach_basis {D : Block ℂ d n} (ho : P*Q=0) (hu : AxisMap P Q U)
    (ha : Aᴴ*A=1) (hb : Bᴴ*B=1) (hpa : plane A=P) (hqb : plane B=Q)
    (fa : Entries F A) (fb : Entries F B) (hd : Dᴴ*D=1) (fd : Entries F D)
    (hx : P*D = 0) (hy : Q*D = 0) (hn : 2*s ≤ n) (he : B = U*A) :
    ∃ W : Table Vertex d, Linked F P Q W ∧ ∀ σ, W (out σ) = graph P Q U σ := by
  obtain ⟨Z,hz,ht,hf,hb,hc⟩ := front_complete ho ha hb hpa hqb fa fb hd fd hx hy hn
  let H := plane ∘ Z
  have hh (i) : Entries F (H i) := (hf i).mul (hf i).star
  have h₁ : filler H (.inl (false,false)) = P := by change plane (Z _) = P;rwa [hz]
  have h₂ : filler H (.inl (true,false)) = Q := by change plane (Z _) = Q;rwa [ht]
  have hU : AxisMap (filler H (.inl (false,false))) (filler H (.inl (true,false))) U := by
    rwa [h₁,h₂]
  obtain ⟨W,hw,hw',hk,hs⟩ := reader_extend_field (filler H) (filler_clique hc) (filler_full hc)
    (filler_field hh) hb hf hU (by rw [hz,ht,he])
  rw [h₁,h₂] at hs
  exact ⟨W,⟨hw,hk,(congrFun hw' (.inl (false,false))).trans h₁,
    (congrFun hw' (.inl (true,false))).trans h₂⟩,hs⟩

theorem attach_pair (hp : IsProjection P) (hq : IsProjection Q) (ho : P*Q=0)
    (fp : Entries F P) (fq : Entries F Q) (hu : AxisMap P Q U) (fu : Entries F U)
    (hl : 4*P.rank ≤ d) :
    ∃ W : Table Vertex (d*Factor.copies F),
      Linked F (amplify (Factor.copies F) P) (amplify (Factor.copies F) Q) W ∧
      ∀ σ, W (out σ) = amplify (Factor.copies F) (graph P Q U σ) := by
  obtain ⟨n,D,hd,fd,hx,hy,hn⟩ := lift_residue hp hq ho fp fq rfl hu.ranks.symm hl
  obtain ⟨A,fa,ha,he⟩ := Compiler.basis_at_rank hp fp rfl
  have haU := axis_repeat (Factor.copies F) hu
  obtain ⟨hb,hb'⟩ := next_axis haU ha he
  have hO := congrArg (amplify (Factor.copies F)) ho
  rw [amplify_mul,map_zero] at hO
  obtain ⟨W,hw,hs⟩ := attach_basis hO haU ha hb he hb' fa ((Compiler.amplified_entries fu _).mul fa)
    hd fd hx hy hn rfl
  exact ⟨W,hw,fun σ => (hs σ).trans (graph_repeat _ _ _ _ _)⟩

theorem decode_pair {W : Table Vertex d} (h : Linked F P Q W) :
    P*Q=0 ∧ P.rank=Q.rank ∧ ∃ U, AxisMap P Q U ∧ Entries F U ∧
      ∀ σ, W (out σ) = graph P Q U σ := by
  have ho : P*Q=0 := by
    rw [← h.left,← h.right]
    exact (reader_clique h.fits .r₁).orth (.inl (false,false)) (.inl (true,false)) (by decide)
  have he : (W src).rank=(W dst).rank ∧ ∃ U, AxisMap (W src) (W dst) U ∧
      ∀ σ, W (out σ) = graph (W src) (W dst) U σ := reader_read h.fits h.full
  rw [h.left,h.right] at he
  obtain ⟨hr,U,hu,hc⟩ := he
  refine ⟨ho,hr,U,hu,hu.port_field ho ?_ ?_,hc⟩
  · rw [← h.left];exact h.fits.coeff _
  · rw [← hc];exact h.fits.coeff _

end BoundaryDomains.Bounds.Panels
