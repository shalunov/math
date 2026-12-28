import RelaySignedResidual
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

def residualStage (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (A F : (extension M g).obj) (a π : V.obj) :=
  ∃ Q R, ∃ s : Cross.Stage V P L T D₀ Q R a, ∃ X Y U S, Mounted s X Y U S ∧
    let K := s.world g
    let E := extension M g
    let v := checkInclusion M g
    ∃ j : Inclusion K E,
      (∀ x, j.j ((checkInclusion s.site (s.before g)).j x) = v.j x) ∧
      CH K ∧ j.j K.omegaOne = E.omegaOne ∧ j.j K.omegaTwo = E.omegaTwo ∧
      ∃ B f, K.Rel (C K) (C K) B (fun x y => E.atPair A (j.j x) (j.j y)) ∧
        reflectedList j ((checkInclusion s.site (s.before g)).j π) B f A F ∧ vertical K B ∧
        ∃ W : Stock K, ∃ z : Generic (tripleOrder W) (s.active g W), FactorTower j W z ∧
          ∃ i : Inclusion (Ext (factor_first z)) E, (∀ t, i.j (ck (factor_first z) t) = j.j t) ∧
          ∃ r u H Z, FromStems i (secondFilter z) r ∧ RealizedSeries E (i.j (Dyadic.F (factor_first z))) r u H ∧
            ZeroRule E u ∧ OldTrace j B u Z ∧
            ∃ X₁ Y₁ K₁ U₁ F₁ c d t, Circuit K X₁ Y₁ U₁ F₁ ∧ K.mem c X₁ ∧ Grid K d ∧
              (∀ x, E.mem x (C E) → (E.mem x Z ↔ pairedTest E (j.j X₁) (j.j Y₁) (j.j K₁) (j.j d) (j.j c) x t)) ∧
              ∃ D k n m, constraints K D ∧ K.Map k (C K) D ∧ compiled K X₁ Y₁ K₁ d c k ∧
                bothSigns E (i.j n) (i.j m) t E.omega ∧ signedResidual s M g j z i B D k n m t

theorem residual_stage (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {A F : (extension M g).obj} (w : stageData sys M g A F a π) : residualStage sys M g A F a π := by
  obtain ⟨Q,R,s,X,Y,U,S,o,j,w,ch,h,h',B,f,v,c,b,_,W,z,y,i,d,r,u,H,Z,m,p,q,e,l⟩ := w
  obtain ⟨X₁,Y₁,K₁,U₁,F₁,c',d',t,l₀,l₁,l₂,l₃,D,k,n,m',a₀,a₁,a₂,a₃,a₄,_⟩ := l
  exact ⟨Q,R,s,X,Y,U,S,o,j,w,ch,h,h',B,f,v,c,b,W,z,y,i,d,r,u,H,Z,m,p,q,e,
    X₁,Y₁,K₁,U₁,F₁,c',d',t,l₀,l₁,l₂,l₃,D,k,n,m',a₀,a₁,a₂,a₄,
    signed_residual s M g j w z i d a₁ a₃ a₄⟩

end IU13B2.Dyadic.InternalTree.Loom
