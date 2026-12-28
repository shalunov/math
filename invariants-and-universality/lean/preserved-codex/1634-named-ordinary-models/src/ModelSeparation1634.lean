import ClosedBorel1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {a b c t O H τ r N L T : ZFSet.{u}} (B : Ground M l)

def PositiveModel (N a b c : ZFSet.{u}) :=
  DisplayLow N a b c ∧ ∃ Y D, Pow N omega Y ∧ UniversalSquare N Y D ∧
    InternalFSigma N Y D ∧ AllFSigma D Y ∧ SigmaCertificate N Y D ∧ BorelDecoder N Y D

include B in
theorem positive_model (w : OrdinaryWorld M N) (q : SigmaModel N a b c) :
    PositiveModel N a b c := by
  obtain ⟨l,Y,D,y,d,i,s,k⟩ := q
  exact ⟨l,Y,D,y,d,i,k,s,fsigma_borel B w.toSpace w.includeGround y.1 d.1 d.2.1 i⟩

structure Alternatives (M N L T a b c : ZFSet.{u}) : Prop where
  first : OrdinaryWorld M N ∧ PositiveModel N a b c
  second : OrdinaryWorld M L ∧ CohenModel L a b c
  third : OrdinaryWorld M T ∧ PlainOutcome T a b c
  separate : N ≠ L ∧ N ≠ T ∧ L ≠ T

include B in
theorem compare_models (n : OrdinaryWorld M N ∧ SigmaModel N a b c)
    (l : OrdinaryWorld M L ∧ CohenModel L a b c)
    (t : OrdinaryWorld M T ∧ PlainOutcome T a b c) :
    Alternatives M N L T a b c := by
  have p := positive_model B n.1 n.2
  refine ⟨⟨n.1,p⟩,l,t,?_⟩
  obtain ⟨_,Y,D,y,d,_,_,_,z⟩ := p
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact l.2.2 ⟨Y,D,y,d,z⟩
  · rintro rfl
    exact t.2.2.2 ⟨D,Y,y,d⟩
  rintro rfl
  exact t.2.2.2 l.2.1.2.1

def FourWorlds (M M₃ N L T a b c : ZFSet.{u}) :=
  (OrdinaryWorld M M₃ ∧ Next M₃ omega a ∧ Next M₃ a b ∧ Next M₃ b c ∧
    PowerSize M₃ omega c ∧ UniversalFour M₃ c) ∧ Alternatives M N L T a b c

variable {P : Plain M a b c} {C : Comparison P O H} {A : Continuation C τ r}

theorem four_worlds {D : FirstStages M a c t} {J G I K}
    (j : FirstModels B D b J) (k : ComparisonModels B A G I K) :
    FourWorlds M (extension D.full J) (extension A.full G) (extension C.full I)
      (extension P.full K) a b c :=
  ⟨⟨j.m3,j.finalSize.1,j.finalSize.2.1,j.finalSize.2.2.1,j.finalSize.2.2.2,j.universal⟩,
    compare_models B k.positiveModel k.cohenModel k.plainModel⟩

end IU1634.Internal
