import WeftLocalSystem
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

def stageData (sys : System V P L T D₀ φ ψ)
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
        reflectedList j ((checkInclusion s.site (s.before g)).j π) B f A F ∧ vertical K B ∧ localSystem K B ∧
        ∃ W : Stock K, ∃ z : Generic (tripleOrder W) (s.active g W), FactorTower j W z ∧
          ∃ i : Inclusion (Ext (factor_first z)) E, (∀ t, i.j (ck (factor_first z) t) = j.j t) ∧
          ∃ r u H Z, FromStems i (secondFilter z) r ∧ RealizedSeries E (i.j (Dyadic.F (factor_first z))) r u H ∧
            ZeroRule E u ∧ OldTrace j B u Z ∧ captured (factor_first z) B j i u Z


theorem stage_data [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {A F : (extension M g).obj} (t : bothAt sys M g A F a π) : stageData sys M g A F a π := by
  obtain ⟨Q,R,s,X,Y,U,S,b,j,v,c,o,l,B,f,q,m,w,h⟩ := t
  have : Countable (s.world g).obj := extension_countable s.site (s.before g)
  exact ⟨Q,R,s,X,Y,U,S,b,j,v,c,o,l,B,f,q,m,w,local_system c w,h⟩

def reflectedSystems (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G) :=
  let E := extension M g
  ∀ A, ContinuousTests E A → vertical E A → ∀ C₀, Bank13B2.Club V C₀ →
    ∃ π F, Grid V π ∧ sectionList E ((checkInclusion M g).j π) A F ∧
      ∃ B, Bank13B2.Club V B ∧ V.sub B C₀ ∧
        (∃ a, V.mem a B ∧ V.Cofinality V.omegaOne a) ∧
        ∀ a, V.mem a B → V.Cofinality V.omegaOne a → stageData sys M g A F a π

theorem reflected_systems [Countable V.obj] (sys : System V P L T D₀ φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G) :
    reflectedSystems sys M g := by
  intro A t w C₀ b
  obtain ⟨π,F,d,u,B,p,c,k⟩ := both_club sys hc M g A t w b
  exact ⟨π,F,d,u,B,p,c,club_one p,fun _ m n => stage_data sys M g (k _ m n)⟩

end IU13B2.Dyadic.InternalTree.Loom
