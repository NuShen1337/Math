import Statement.Foundations.EdgeContexts.EdgeAnswers
import Theoretical.Foundations.Reader.CliqueRank

/-! # Products on adjacent questions define compatible edge measurements -/

noncomputable section
namespace BoundaryDomains.Oracular

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
variable {d : ℕ} {F : Coeff} {P : Table (V × W) d}
variable {Q : Table (Cell G H) d}

theorem product_projection (hp : Map F G H P) (c : Cell G H) :
    IsProjection (extend G H P c) := by
  have h : Commute (P (point c false)) (P (point c true)) := by
    rcases c with p|⟨e,a⟩
    · exact Commute.refl _
    exact hp.commute _ _ e.property.1 _ _
  have h₀ := hp.proj (point c false).1 (point c false).2
  have h₁ := hp.proj (point c true).1 (point c true).2
  change IsProjection (P (point c false)) at h₀
  change IsProjection (P (point c true)) at h₁
  constructor
  · rw [extend,conjTranspose_mul,h₀.hermitian,h₁.hermitian,h.eq]
  · rw [extend,mul_assoc,← mul_assoc (P (point c true)),← h.eq,mul_assoc,h₁.idem,
      ← mul_assoc,h₀.idem]

theorem product_support (hp : Map F G H P) (c : Cell G H) (i : Bool) :
    P (point c i) * extend G H P c = extend G H P c := by
  have h := hp.proj (point c i).1 (point c i).2
  change IsProjection (P (point c i)) at h
  cases i
  · rw [extend,← mul_assoc,h.idem]
  · have ht : extend G H P c * P (point c true) = extend G H P c := by
      rw [extend,mul_assoc,h.idem]
    have hh := congrArg Matrix.conjTranspose ht
    rwa [conjTranspose_mul,h.hermitian,(product_projection hp c).hermitian] at hh

theorem product_fits (hp : Map F G H P) : Fits F (graph G H).Adj 0 (extend G H P) := by
  refine ⟨product_projection hp,fun c => Coeff.product
    (A:=P (point c false)) (B:=P (point c true)) (hp.coeff _ _) (hp.coeff _ _),?_⟩
  rintro a b ⟨i,j,hs,hd⟩
  have hz : P (point a i) * P (point b j) = 0 := by
    have he := hp.orth (point a i).1 _ _ hd
    rw [hs] at he
    change P ((point a i).1,(point a i).2) * P ((point b j).1,(point b j).2) = 0
    rwa [hs]
  have hx : extend G H P a * P (point a i) = extend G H P a :=
    (hp.proj _ _).reverse (product_projection hp a) (product_support hp a i)
  exact norm_le_zero_iff.mpr (calc
    _ = (extend G H P a * P (point a i)) * (P (point b j) * extend G H P b) := by
          rw [hx,product_support hp b j]
    _ = 0 := by rw [← mul_assoc,mul_assoc _ (P (point a i)),hz,mul_zero,zero_mul])

theorem product_complete (hp : Map F G H P) (e : Link G) :
    ∑ a, joint (extend G H P) e a = 1 := by
  let v (a : W × W) := P (e.val.1,a.1) * P (e.val.2,a.2)
  have hz (a : W × W) (ha : a ∉ Set.range (Subtype.val : Answer H → W × W)) : v a = 0 :=
    hp.edge _ _ e.property.1 _ _ fun h => ha ⟨⟨a,h⟩,rfl⟩
  rw [Fintype.sum_of_injective Subtype.val Subtype.val_injective
    (joint (extend G H P) e) v hz (fun _ => rfl),Fintype.sum_prod_type]
  simp only [v,← Matrix.mul_sum,hp.complete,Matrix.mul_one]

end BoundaryDomains.Oracular
