import RelayHeightBound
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

def copiesOrder (V : ZFCModel.{0}) (π b f x : V.obj) :=
  ∀ i j, Bit V π x i j ↔ ∃ a k, V.mem a b ∧ V.mem k a ∧ V.atPair f a i ∧ V.atPair f k j

theorem copiesOrder.make (d : Grid V π) (p : V.mem b V.omegaOne) (m : V.Map f b V.omega) :
    ∃ x, V.mem x (C V) ∧ copiesOrder V π b f x := by
  obtain ⟨x,e⟩ := V.cut V.omega (push π (push b (V.env f))) (fun s =>
    ∃ a k i j, V.mem a (s 2) ∧ V.mem k a ∧ V.atPair (s 3) a i ∧ V.atPair (s 3) k j ∧
      Address V (s 1) i j (s 0)) (by unfold Address; int16410)
  change ∀ n, V.mem n x ↔ V.mem n V.omega ∧ ∃ a k i j, V.mem a b ∧ V.mem k a ∧
    V.atPair f a i ∧ V.atPair f k j ∧ Address V π i j n at e
  refine ⟨x,(V.laws.power_spec _ _).mpr (fun _ u => ((e _).mp u).1),?_⟩
  intro i j
  constructor
  · rintro ⟨_,w,z⟩
    obtain ⟨_,_,_,_,_,a,k,q,r,t⟩ := (e _).mp w
    obtain ⟨rfl,rfl⟩ := d.unique z t
    exact ⟨_,_,a,k,q,r⟩
  rintro ⟨a,k,h,l,q,r⟩
  have u := V.laws.omegaOne_spec.1.1.2.1 _ p _ h _ l
  have z : V.mem i V.omega := (map_at m q) ▸ (m.2 _ h).1
  have z' : V.mem j V.omega := (map_at m r) ▸ (m.2 _ u).1
  obtain ⟨_,t,o⟩ := d.total z z'
  exact ⟨_,(e _).mpr ⟨t,_,_,_,_,h,l,q,r,o⟩,o⟩

theorem copiesOrder.wf (h : copiesOrder V π b f x) (p : V.mem b V.omegaOne)
    (m : V.Map f b V.omega) (s : V.InjOn f b) : relationWF V V.omega π x := by
  rintro S _ ⟨l,q⟩
  obtain ⟨Y,y⟩ := V.cut b (push S (V.env f))
    (fun t => ∃ i, V.mem i (t 1) ∧ V.atPair (t 2) (t 0) i) (by int16410)
  change ∀ u, V.mem u Y ↔ V.mem u b ∧ ∃ i, V.mem i S ∧ V.atPair f u i at y
  by_cases z : Y = V.empty
  · refine ⟨l,q,?_⟩
    intro j _ e
    obtain ⟨_,_,a,_,c,_⟩ := (h _ _).mp e
    exact V.laws.empty_spec _ (z ▸ (y _).mpr ⟨a,_,q,c⟩)
  obtain ⟨u,k,t⟩ := V.laws.foundation Y z
  obtain ⟨a,i,o,w⟩ := (y _).mp k
  refine ⟨i,o,?_⟩
  intro j n e
  obtain ⟨u',v,a',v',w',r⟩ := (h _ _).mp e
  have eq := s _ _ a a' ((map_at m w).trans (map_at m w').symm)
  subst u'
  exact t _ v' ((y _).mpr ⟨V.laws.omegaOne_spec.1.1.2.1 _ p _ a _ v',_,n,r⟩)

theorem realize_height (d : Grid V π) (n : V.mem a V.omegaOne) :
    ∃ x, V.mem x (C V) ∧ relationWF V V.omega π x ∧
      ∃ i, V.mem i V.omega ∧ reachesHeight V V.omega π x i a := by
  obtain ⟨b,p,t⟩ := ZFCModel.larger (one_inf V) n
  obtain ⟨f,m,s⟩ := below_one p
  obtain ⟨x,r,h⟩ := copiesOrder.make d p m
  refine ⟨x,r,h.wf p m s,_,(m.2 _ t).1,f,?_⟩
  intro u i
  have k := V.laws.omegaOne_spec.1.1.2.1 _ p _ t _ i
  refine ⟨_,(m.2 _ k).1,(m.2 _ k).2,(h _ _).mpr ⟨_,_,t,i,(m.2 _ t).2,(m.2 _ k).2⟩,?_⟩
  exact fun _ _ j e => (h _ _).mpr ⟨_,_,k,j,(m.2 _ k).2,e⟩

end IU13B2.Dyadic.InternalTree.Loom
