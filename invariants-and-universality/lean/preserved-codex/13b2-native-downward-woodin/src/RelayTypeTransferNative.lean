import RelayEmbeddingRestrictNative
import RelayMarkedTypeNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom

private def typeTruthIn (V : ZFCModel.{0}) (M C S a T : V.obj) :=
  ∀ c, V.mem c M → (V.mem c T ↔ V.mem c C ∧
    ∃ p, V.mem p M ∧ V.mem p S ∧ OrderedIn V M p c a)

private def PackedType (V : ZFCModel.{0}) (M C T Q : V.obj) :=
  ∀ S, V.mem S M → ∀ a, V.mem a M →
    OrderedIn V M Q S a → typeTruthIn V M C S a T

private theorem packedType_adm (V : ZFCModel.{0}) :
    Adm V (fun M s => PackedType V M (s 0) (s 1) (s 2)) := by
  have p := ordered_test V 6 5 4 (by decide) (by decide) (by decide)
  have q := ordered_test V 2 3 4 (by decide) (by decide) (by decide)
  have h := ((Emb.member V 5 1).iff ((Emb.member V 5 0).and
    (((Emb.member V 6 3).and p).some 6)) |>.all 5)
  refine ((q.imp h).all 4 |>.all 3).congr ?_
  intro M s
  simp (disch := decide) only [PackedType,typeTruthIn,Function.update_self,Function.update_of_ne]

private theorem typeTruthIn_iff {V : ZFCModel.{0}} {M C S a T : V.obj}
    (tm : V.isTrans M) (cM : V.mem C M) (sM : V.mem S M)
    (aM : V.mem a M) (tM : V.mem T M) :
    typeTruthIn V M C S a T ↔ typeTruth V C S a T := by
  constructor
  · intro h c
    constructor
    · intro ht
      have c₀ := tm _ tM _ ht
      obtain ⟨hc,p,pM,pS,op⟩ := (h _ c₀).mp ht
      have ep := (ordered_in_iff tm pM c₀ aM).mp op
      exact ⟨hc,ep ▸ pS⟩
    · rintro ⟨hc,hp⟩
      have c₀ := tm _ cM _ hc
      have pM := tm _ sM _ hp
      exact (h _ c₀).mpr ⟨hc,_,pM,hp,(ordered_in_iff tm pM c₀ aM).mpr rfl⟩
  · intro h c c₀
    constructor
    · intro ht
      obtain ⟨hc,hp⟩ := h _ |>.mp ht
      have pM := tm _ sM _ hp
      exact ⟨hc,_,pM,hp,(ordered_in_iff tm pM c₀ aM).mpr rfl⟩
    · rintro ⟨hc,p,pM,pS,op⟩
      have ep := (ordered_in_iff tm pM c₀ aM).mp op
      exact (h _).mpr ⟨hc,ep ▸ pS⟩

/-- Whole actual satisfaction sections transfer on both interpreted ranks.
The bridge ranges over all formula codes in the image syntax stock, not
merely codes in the pointwise image or externally standard codes. -/
theorem elementary_marked_type {V : ZFCModel.{0}} {X Y j C S a T : V.obj}
    (j₀ : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (cX : V.mem C X) (sX : V.mem S X) (aX : V.mem a X) (tX : V.mem T X)
    (pX : V.mem (V.ordered S a) X) (h : typeTruth V C S a T) :
    typeTruth V (V.app j C) (V.app j S) (V.app j a) (V.app j T) := by
  let Q := V.ordered S a
  have b : PackedType V X C T Q := by
    intro S' s' a' a₀ o
    have eq := (ordered_in_iff tx pX s' a₀).mp o
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact (typeTruthIn_iff tx cX sX aX tX).mpr h
  have q : Adm V (fun M s => OrderedIn V M (s 0) (s 1) (s 2)) :=
    ordered_test V 0 1 2 (by decide) (by decide) (by decide)
  have imq := (j₀.transfer3 q pX sX aX).mp ((ordered_in_iff tx pX sX aX).mpr rfl)
  have image := ((j₀.transfer3 (packedType_adm V) cX tX pX).mp b) _
    (j₀.1.2 _ sX).1 _ (j₀.1.2 _ aX).1 imq
  exact (typeTruthIn_iff ty (j₀.1.2 _ cX).1 (j₀.1.2 _ sX).1
    (j₀.1.2 _ aX).1 (j₀.1.2 _ tX).1).mp image

end IU13B2.Dyadic.InternalTree.Loom
