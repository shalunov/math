import RelayBindRoute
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


theorem Serving.move [Countable V.obj] (h : Serving V U J B R)
    (it : Iteration V P L T D₀) (o : V.Ordinal δ) (sub : V.sub δ J) (a : V.sub δ V.omegaTwo)
    (e : travels V Ω P L U B R Z S δ)
    (g : gate V Ω P L U B R Z S δ i b N F) (v : V.mem d U) :
    ∃ j q K H, gate V Ω P L U B R Z S δ j q K H ∧ gateStep V P L B R i b N F j q K H ∧
      punctual V P L B R δ d j q H := by
  obtain ⟨m,A,X,k,c,r⟩ := g
  have z : ∃ j, V.mem j δ ∧ V.sub i j ∧ (V.mem d δ → V.sub d j) := by
    by_cases t : V.mem d δ
    · rcases o.2.2 _ _ m t with rfl|l|l
      · exact ⟨_,m,refl _,fun _ => refl _⟩
      · exact ⟨_,t,o.2.1 _ t _ l,fun _ => refl _⟩
      exact ⟨_,m,refl _,fun _ => o.2.1 _ m _ l⟩
    exact ⟨_,m,refl _,fun y => (t y).elim⟩
  obtain ⟨j,n,l,w⟩ := z
  have y : ∃ D, DenseOn V B R D ∧ V.mem D U ∧ (DenseOn V B R d → d = D) := by
    by_cases t : DenseOn V B R d
    · exact ⟨d,t,v,fun _ => rfl⟩
    exact ⟨B,⟨refl _,fun _ y => ⟨_,y,h.law.refl _ y⟩⟩,h.carrier,fun y => (t y).elim⟩
  obtain ⟨D,t,x,u⟩ := y
  obtain ⟨H,r',z⟩ := h.improve it (sub _ m) (a _ m) k x t c r
  obtain ⟨C,k'⟩ := cut_exists V B j
  obtain ⟨Y,c'⟩ := cut_exists V P j
  obtain ⟨q,K,p,y,b'⟩ := e i j m n l A X C Y k c k' c' b N H r'
  have z' : necessary V P L q (improves V D R F H) := by
    intro _ G g i₀
    have q₀ := ((c' _).mp y.1).1
    exact z _ _ g (g.weaker _ i₀ _ ⟨q₀,((c _).mp r.1).1,
      (it.projections.restrict _ (a _ m) _ _ q₀ p).2.1⟩)
  refine ⟨j,q,K,H,⟨n,C,Y,k',c',y⟩,⟨l,p,⟨A,k,b'⟩,?_⟩,w,?_⟩
  · intro _ G g i₀ p₀ h₀
    have f := z' _ _ g i₀ p₀ h₀
    exact ⟨t.1 _ f.1,f.2⟩
  intro a₀ o' G g z₀ p₀ h₀
  rw [u a₀]
  obtain ⟨_,m',_,_,un⟩ := (y.2.2.2 o' G g z₀).1.2.1
  refine ⟨(z' _ _ g z₀ _ h₀).1,?_⟩
  intro p' h'
  rw [un _ h₀,un _ h']
  exact h.law.refl _ m'

end IU13B2.Dyadic.InternalTree.Loom
