import RelayTypeTransferNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom

private theorem subIn_adm (V : ZFCModel.{0}) :
    Adm V (fun M s => ∀ x, V.mem x M → V.mem x (s 0) → V.mem x (s 1)) := by
  refine ((Emb.member V 3 0).imp (Emb.member V 3 1) |>.all 3).congr ?_
  intro M s
  simp (disch := decide) only [Function.update_self,Function.update_of_ne]

theorem elementary_sub {V : ZFCModel.{0}} {X Y j A B : V.obj}
    (e : Elementary V X Y j) (ty : V.isTrans Y) (aX : V.mem A X)
    (bX : V.mem B X) (h : V.sub A B) :
    V.sub (V.app j A) (V.app j B) := by
  have src : ∀ x, V.mem x X → V.mem x A → V.mem x B := fun x _ => h x
  have target := (e.transfer3 (subIn_adm V) aX bX aX).mp src
  exact fun x hx => target x (ty _ (e.1.2 _ aX).1 _ hx) hx

/-- An actual projection to a sublanguage obtained by retaining a stock
of admissible formula codes. The order of image and projection commutes:
a projected type constructed by Separation in the target is exactly the
image of the source projected type. -/
theorem elementary_projected_type
    {V : ZFCModel.{0}} {X Y j C C' S a T T' : V.obj}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (cX : V.mem C X) (c'X : V.mem C' X) (sX : V.mem S X) (aX : V.mem a X)
    (tX : V.mem T X) (t'X : V.mem T' X) (pX : V.mem (V.ordered S a) X)
    (sublanguage : V.sub C' C) (h : typeTruth V C S a T) (k : typeTruth V C' S a T') :
    (∀ c, V.mem c (V.app j T') ↔ V.mem c (V.app j C') ∧ V.mem c (V.app j T)) ∧
    (∀ P, typeTruth V (V.app j C') (V.app j S) (V.app j a) P → P = V.app j T') := by
  have h₁ := elementary_marked_type e tx ty cX sX aX tX pX h
  have k₁ := elementary_marked_type e tx ty c'X sX aX t'X pX k
  have inc := elementary_sub e ty c'X cX sublanguage
  obtain ⟨P, hp, hr⟩ := actual_type_restriction h₁ inc
  have eP := type_section_unique hp k₁
  exact ⟨eP ▸ hr,fun P hP => type_section_unique hP k₁⟩

end IU13B2.Dyadic.InternalTree.Loom
