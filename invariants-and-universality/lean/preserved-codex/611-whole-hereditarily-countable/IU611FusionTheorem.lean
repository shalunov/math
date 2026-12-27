import IU611WorldReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

theorem reduceGap (ad : ADPlus M) (hc : Cantor M c) (e : EquivalenceOn M c r)
    (h : FusionGap M c r) : Reduction M c r := by
  obtain ⟨u,_,_,_,_,_,code,_,_,x,y,_,_,_,o,v⟩ := h
  have k := v o (IU823FO.TLe.refl o)
  obtain ⟨a,h⟩ := tcExists (M.pair u (IU823FO.degree o))
  have w : Seed M u (IU823FO.degree o) a := h
  obtain ⟨_,_,_,_,_,_,_,_,rest,eqv,_,od,_,prod⟩ := k.2.2 a w
  exact worldReduction ad hc e code w.2.1 w.param rest
    (localClosure ad.ad code.1.1 w rest.1) eqv od prod

theorem hjorthFusion (_natural : Natural M c) (ad : ADPlus M) (hc : Cantor M c)
    (e : EquivalenceOn M c r) (h : FusionGap M c r) : Reduction M c r :=
  reduceGap ad hc e h

theorem dichotomy (ad : ADPlus M) (hc : Cantor M c) (e : EquivalenceOn M c r) :
    Reduction M c r ∨ ¬ CodedFailure M c r := by
  by_cases h : CodedFailure M c r
  · exact .inl (reduceGap ad hc e (fusionGap ad hc e h))
  exact .inr h

end IU611.Fusion
