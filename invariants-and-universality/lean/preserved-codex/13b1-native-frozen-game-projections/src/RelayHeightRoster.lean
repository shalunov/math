import RelayHeightFiber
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

theorem hardPair.distinct (h : hardPair V π A u v β) (e : vertical V A)
    (p : ordinalSamples V π f) (d : Grid V π) :
    ∃ g x y, V.Map g V.omegaOne V.omegaOne ∧ V.InjOn g V.omegaOne ∧
      V.Map x V.omegaOne (C V) ∧ V.InjOn x V.omegaOne ∧ V.Map y V.omegaOne (C V) ∧
      ∀ n, V.mem n V.omegaOne →
        V.app u (V.app f (V.app g n)) = V.app x n ∧ V.app v (V.app f (V.app g n)) = V.app y n := by
  obtain ⟨Y,s,⟨x,m,i⟩,k⟩ := h.roster e p d
  obtain ⟨_,q⟩ := V.relate V.omegaOne V.omegaOne (push f (push u (V.env x)))
    (fun z => ∃ y a, V.atPair (z 4) (z 0) y ∧ V.atPair (z 2) (z 1) a ∧ V.atPair (z 3) a y)
    (by int16410)
  change V.Rel V.omegaOne V.omegaOne _ (fun n b => ∃ y a, V.atPair x n y ∧ V.atPair f b a ∧
    V.atPair u a y) at q
  obtain ⟨g,r,l⟩ := select q (by
    intro n b
    obtain ⟨j,t,w⟩ := ((k _).mp (m.2 _ b).1).2
    exact ⟨_,t,_,_,(m.2 _ b).2,(p.1.2 _ t).2,w ▸ (h.1.1.2 _ (p.1.2 _ t).1).2⟩)
  have X (n) (a : V.mem n V.omegaOne) : V.app u (V.app f (V.app g n)) = V.app x n := by
    obtain ⟨_,_,j,w,z⟩ := l _ a
    rw [map_at p.1 w,map_at m j,map_at h.1.1 z]
  have inj : V.InjOn g V.omegaOne := by
    intro j n a b o
    apply i _ _ a b
    rw [←X _ a,←X _ b,o]
  obtain ⟨_,b⟩ := V.relate V.omegaOne (C V) (push f (push v (V.env g)))
    (fun z => ∃ j a, V.atPair (z 4) (z 0) j ∧ V.atPair (z 2) j a ∧ V.atPair (z 3) a (z 1))
    (by int16410)
  change V.Rel V.omegaOne (C V) _ (fun n y => ∃ j a, V.atPair g n j ∧ V.atPair f j a ∧
    V.atPair v a y) at b
  obtain ⟨y,b',c⟩ := select b (by
    intro n a
    have t := r.2 _ a
    have z := p.1.2 _ t.1
    have w := h.2.1.1.2 _ z.1
    exact ⟨_,w.1,_,_,t.2,z.2,w.2⟩)
  refine ⟨_,x,_,r,inj,⟨m.1,fun _ a => ⟨s _ (m.2 _ a).1,(m.2 _ a).2⟩⟩,i,b',fun n a => ⟨X _ a,?_⟩⟩
  obtain ⟨_,_,j,w,z⟩ := c _ a
  rw [map_at r j,map_at p.1 w,map_at h.2.1.1 z]

theorem high_indices (m : V.Map g V.omegaOne V.omegaOne) (i : V.InjOn g V.omegaOne)
    (b : V.mem a V.omegaOne) :
    ∃ j, V.mem j V.omegaOne ∧ ∀ n, V.mem n V.omegaOne → V.mem j n → V.mem a (V.app g n) := by
  obtain ⟨k,u,r⟩ := ZFCModel.larger (one_inf V) b
  obtain ⟨B,s,c,t⟩ := small_before m i u
  obtain ⟨j,p,q⟩ := first_strict s c
  refine ⟨_,p,?_⟩
  intro n v w
  have o := V.laws.omegaOne_spec.1.1
  have no : ¬V.mem (V.app g n) k := by
    intro l
    have j₁ := q _ ((t _).mpr ⟨v,_,(m.2 _ v).2,l⟩)
    exact not_self (o.2.1 _ v _ w _ j₁)
  rcases o.2.2 _ _ b (m.2 _ v).1 with l|l|l
  · exact (no (l ▸ r)).elim
  · exact l
  exact (no (o.2.1 _ u _ r _ l)).elim

end IU13B2.Dyadic.InternalTree.Loom
