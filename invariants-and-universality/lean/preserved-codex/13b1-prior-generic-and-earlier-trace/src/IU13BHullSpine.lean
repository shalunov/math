import IU13BHullCoordinates

namespace IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short

open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}


theorem spine (o : V.Ordinal d) (i : V.mem a d) (c : Count V A) (h : V.mem a A) :
    ∃ W t f, Spine V A a d W t f := by
  obtain ⟨W,u⟩ := V.cut A (push d (V.env a))
    (fun s => V.mem (s 0) (s 1) ∧ ¬V.mem (s 0) (s 2)) (by int16410)
  change ∀ x, V.mem x W ↔ V.mem x A ∧ V.mem x d ∧ ¬ V.mem x a at u
  have m := (u _).mpr ⟨h,i,not_self V _⟩
  obtain ⟨t,f,b,w,j,r⟩ := compress o (fun _ l => ((u _).mp l).2.1)
    (ZFCModel.trans (sub_bound (fun _ l => ((u _).mp l).1)) c)
  have e : V.app f a = V.empty := by
    apply V.laws.ext
    intro z
    refine iff_of_false ?_ (V.laws.empty_spec _)
    intro n
    obtain ⟨x,k,rfl⟩ := w.2 _ ((ord_mem V.laws.omegaOne_spec.1.1 b).1 _ (w.1.2 _ m).1 _ n)
    exact ((u _).mp k).2.2 ((r _ _ k m).mp n)
  exact ⟨W,t,f,u,e ▸ (w.1.2 _ m).1,b,w,j,r,e⟩

theorem Spine.small (h : Spine V A a d W t f) : Count V W :=
  ZFCModel.trans ⟨_,h.onto.1,h.inj⟩ (below_one h.short)

theorem Spine.before (h : Spine V A a d W t f) (x₀ : V.mem x W) :
    ∀ j, V.mem j (V.app f x) ↔ ∃ y, V.mem y W ∧ V.mem y x ∧ V.app f y = j := by
  intro j
  constructor
  · intro m
    obtain ⟨y,u,rfl⟩ := h.onto.2 _ ((ord_mem V.laws.omegaOne_spec.1.1 h.short).1 _
      (h.onto.1.2 _ x₀).1 _ m)
    exact ⟨_,u,(h.order _ _ u x₀).mp m,rfl⟩
  rintro ⟨y,u,a,rfl⟩
  exact (h.order _ _ u x₀).mpr a

end IU13B1.Hulls
