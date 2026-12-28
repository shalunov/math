import IU13BTailGeneric

namespace IU13B1.Tail
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable {W : ZFCModel.{0}} {M' : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
   {P' : IU11121.Forcing.Order W.toSets} {F₀ : M'.obj}

/-- The full filter, with ground conditions carried across the initial
inclusion, is the quotient filter on the same actual conditions. -/
theorem visible_tail (e : Inclusion V W) (j : Inclusion W M') (v : Inclusion V M')
    (c : ∀ x, j.j (e.j x) = v.j x) (h : Visible v F₀ G) :
    Visible j F₀ (projected e G) := by
  intro x
  rw [h]
  constructor
  · rintro ⟨p,t,rfl⟩
    exact ⟨_,⟨p,t,rfl⟩,c _⟩
  rintro ⟨_,⟨p,t,rfl⟩,rfl⟩
  exact ⟨p,t,(c _).symm⟩

/-- A surjective isomorphism, including interpretations of every
ground name. Its source is forcing over the intermediate model. -/
theorem factor_iso (M : Presentation O) (g : Generic O G) (e : Inclusion V W)
    (j : Inclusion W (extension M g)) (c : ∀ x, j.j (e.j x) = (checkInclusion M g).j x)
    (N : Presentation P') (u : Generic P' (projected e G)) :
    ∃ k : Inclusion (extension N u) (extension M g),
      Function.Surjective k.j ∧ (∀ t, k.j ((checkInclusion N u).j t) = j.j t) ∧
      k.j (filterObj N u) = filterObj M g ∧
      ∀ x, k.j (interpret (extension N u) (filterObj N u) ((checkInclusion N u).j (e.j x))) =
        g.name x := by
  have hv : Visible (checkInclusion M g) (filterObj M g) G := filter_mem M g
  obtain ⟨k,_,b,d⟩ := embed_extension N u (visible_tail e j _ c hv)
  have l (x) : k.j (interpret (extension N u) (filterObj N u) ((checkInclusion N u).j (e.j x))) =
      g.name x := by
    exact (interpret_lift k _ _).trans
      ((congrArg₂ (interpret (extension M g)) d ((b _).trans (c x))).trans (interpret_name M g x))
  refine ⟨k,?_,b,d,l⟩
  intro x
  obtain ⟨q,rfl⟩ := as_name g x
  exact ⟨_,l q⟩

end IU13B1.Tail
