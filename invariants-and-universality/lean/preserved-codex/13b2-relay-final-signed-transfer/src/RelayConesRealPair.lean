import RelayConesFragment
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

open IU11121.Hull

def onFragment (V : ZFCModel.{0}) (l : List Formula) (π z x y : V.obj) (β : Prop) :=
  ∃ U Y P L B, ∃ s : Fin 24 → V.obj, Count V U ∧ Count V Y ∧
    FirstTrace.Fragment V U ∧ (∀ θ ∈ l, admitsCut V U θ) ∧
    finiteProbe V (basicLaws l) z x y β U Y P L B (readWindow s) ∧ s 4 = π

theorem real_pair (d : Grid V π) :
    sectionProbe V (basicLaws l) π z x y β ↔ onFragment V l π z x y β := by
  constructor
  · rintro ⟨U,Y,P,L,B,s,m,h,k⟩
    have u : V.mem π U := k ▸ h.enters 4
    obtain ⟨b,c⟩ := basicLaws.section l h.pair.ground h.omega u d h.axioms
    exact ⟨U,Y,P,L,B,s,ZFCModel.trans (sub_bound h.pair.sub) m,m,b,c,h,k⟩
  rintro ⟨U,Y,P,L,B,s,_,m,_,_,h,k⟩
  exact ⟨U,Y,P,L,B,s,m,h,k⟩

def witnessConflict (M : Presentation O) (r : GraphReader V) (A : V.obj) (l : List Formula) :=
  ∃ π z a b x y, Grid V π ∧ V.mem z (C V) ∧ V.mem a (C V) ∧ V.mem b (C V) ∧
    V.mem x (C V) ∧ V.mem y (C V) ∧ ¬ pairReal V π a x y ∧
    (∀ β : Prop, (V.atPair A x y ↔ β) ↔ markedPossible M r π z a b x y β) ∧
    ∃ β : Prop, ¬ (V.atPair A x y ↔ β) ∧ (V.atPair A x y ↔ ¬ β) ∧
      ¬ codedPossible M r π z x y β ∧ codedPossible M r π z x y (¬ β) ∧
      onFragment V l π z x y β ∧ onFragment V l π z x y (¬ β) ∧
      ∀ j, onFragment V j π z x y (¬ β)

theorem splitReader.conflict {r : GraphReader V} (k : splitReader M r A (basicLaws l)) :
    witnessConflict M r A l := by
  obtain ⟨π,z,a,b,g,m,n,p,h,y⟩ := k
  obtain ⟨x,u,r₀,s,w,β,o,v,t,d,_,q,_,j,b'⟩ := y ((basicLaws.true_in l).at_reader _ _ _ _)
  refine ⟨π,z,a,b,x,u,g,m,n,p,r₀,s,w,h _ _ r₀ s,β,o,v,t,d,
    (real_pair g).mp q,(real_pair g).mp j,?_⟩
  intro l'
  apply (real_pair g).mp
  apply (exact_numeric_probe _ g m r₀ s _).mp
  exact b' _ ((basicLaws.true_in l').at_reader _ _ π z x u r₀ s)

end IU13B2.Dyadic.InternalTree.Loom
