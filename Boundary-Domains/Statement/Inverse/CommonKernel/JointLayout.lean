import Statement.Inverse.CommonKernel.JointTrees

/-! # The concrete combinatorial data of a common-kernel layout -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

structure Wiring (L : J → Expr V) where
  design : Design L
  source : ∀ r, design.frame.src r = src r
  target : ∀ r, design.frame.tgt r = dst r
  testPin : ∀ a, design.pin a = pin a
  level : ∀ r, design.depth r = depth r
  base : ∀ a, (design.tree a).base = anchor L
  nodes : ∀ a, (design.tree a).keep = keep a
  parent : ∀ a i, (design.tree a).parent i = prev a i
  link : ∀ a i, (design.tree a).via i = through a i
  polarity : ∀ a i, (design.tree a).bit i = bit a i

end BoundaryDomains.Common
