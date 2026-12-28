import RelayUniformLive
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

theorem columnLink.agree (h : columnLink V π r D s T f)
    (b : Diagram V π Y d r) (b' : Diagram V π X g s)
    (a : downwardClosed V π r D) (a' : downwardClosed V π s T)
    (m : V.mem i D) (n : V.mem j T) (u : Bit V π f i j) : V.app d i = V.app g j := by
  have w := (V.laws.power_spec _ _).mp a.1
  have w' := (V.laws.power_spec _ _).mp a'.1
  obtain ⟨R,k⟩ := V.cut D (push π (push f (push d (push g (V.env T)))))
    (fun z => ∃ j x y, V.mem j (z 5) ∧ Bit V (z 1) (z 2) (z 0) j ∧
      V.atPair (z 3) (z 0) x ∧ V.atPair (z 4) j y ∧ x ≠ y)
    (by unfold Bit Address; int16410)
  change ∀ p, V.mem p R ↔ V.mem p D ∧ ∃ j x y, V.mem j T ∧ Bit V π f p j ∧
    V.atPair d p x ∧ V.atPair g j y ∧ x ≠ y at k
  by_contra z
  have v := (k _).mpr ⟨m,j,_,_,n,u,(b.list.2 _ (w _ m)).2,(b'.list.2 _ (w' _ n)).2,z⟩
  have y := (V.laws.power_spec _ _).mpr (fun _ x => w _ ((k _).mp x).1)
  obtain ⟨q,t,l⟩ := b.wellFounded R y (fun e => V.laws.empty_spec _ (e ▸ v))
  obtain ⟨e,p,x₀,y₀,c,r₀,o,o',ne⟩ := (k _).mp t
  rw [←map_at b.list o,←map_at b'.list o'] at ne
  have eq (v z) (d₀ : V.mem v D) (g₀ : V.mem z T) (m₀ : Bit V π f v z)
      (e₀ : Bit V π r v q) : V.app d v = V.app g z := by
    by_contra j
    exact l _ ((k _).mpr ⟨d₀,z,_,_,g₀,m₀,(b.list.2 _ (w _ d₀)).2,
      (b'.list.2 _ (w' _ g₀)).2,j⟩) e₀
  apply ne
  apply V.laws.ext
  intro x
  constructor
  · intro l'
    obtain ⟨v,m₀,rfl⟩ := b.onto _ (b.transitive _ (b.list.2 _ (w _ e)).1 _ l')
    have r₁ := (b.bit _ _ m₀ (w _ e)).mpr l'
    have d₀ := a.2.2 _ _ e m₀ r₁
    obtain ⟨z,g₀,h₀⟩ := h.forward _ d₀
    rw [eq _ _ d₀ g₀ h₀ r₁]
    exact (b'.bit _ _ (w' _ g₀) (w' _ c)).mp ((h.paired _ _ e c r₀ _ _ d₀ g₀ h₀).mp r₁)
  intro l'
  obtain ⟨z,m₀,rfl⟩ := b'.onto _ (b'.transitive _ (b'.list.2 _ (w' _ c)).1 _ l')
  have s₁ := (b'.bit _ _ m₀ (w' _ c)).mpr l'
  have g₀ := a'.2.2 _ _ c m₀ s₁
  obtain ⟨v,d₀,h₀⟩ := h.backward _ g₀
  have r₁ := (h.paired _ _ e c r₀ _ _ d₀ g₀ h₀).mpr s₁
  rw [←eq _ _ d₀ g₀ h₀ r₁]
  exact (b.bit _ _ (w _ d₀) (w _ e)).mp r₁

end IU13B2.Dyadic.InternalTree.Loom
