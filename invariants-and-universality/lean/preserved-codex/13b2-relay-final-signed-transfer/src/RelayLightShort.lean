import RelayLightDrop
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


theorem localJoint.shrink (m : localJoint V Y W X P Q T L)
    (v : V.mem t T) (r : Refines (tripleOrder W) w t) (a : MarkStem V k w n) :
    ∃ z, V.mem z T ∧ Refines (tripleOrder W) w z ∧ MarkStem V k z n := by
  obtain ⟨p,x,y,b,rfl,_⟩ := (m.2.2.2.2.2.1 _).mp v
  obtain ⟨u,K,_,rfl⟩ := split_stock W ((m.2.1 _).mp b).2
  obtain ⟨q,s,H,l,rfl,i,j⟩ := a
  have e := (triple_iff W _ _ _).mp r.1
  have z := m.drop x e.2.1
  have h := ((step_iff _ _ _ _ _ _ _).mp r.2.2).1
  refine ⟨_,z,⟨r.1,m.triple z,(step_iff _ _ _ _ _ _ _).mpr ⟨h,refl _,?_,?_⟩⟩,
    _,_,_,_,rfl,i,j⟩
  · exact fun _ k => (V.laws.empty_spec _ k).elim
  exact fun _ k => (V.laws.empty_spec _ k).elim

theorem localJoint.mark (m : localJoint V Y W X P Q T L)
    (g : Generic (tripleOrder W) G) (h : LocalFilter V T L Y (filtered V T G)) :
    (∃ x ∈ G, MarkStem V k x n) ↔ ∃ x ∈ filtered V T G, MarkStem V k x n := by
  refine ⟨?_,fun ⟨_,j,l⟩ => ⟨_,j.1,l⟩⟩
  rintro ⟨x,i,j⟩
  obtain ⟨t,b,c⟩ := h.inhabited
  obtain ⟨w,v,r,z⟩ := g.directed _ b _ i
  obtain ⟨_,y,u,e⟩ := m.shrink c r (mark_step z j)
  exact ⟨_,⟨g.weaker _ v _ u,y⟩,e⟩

end IU13B2.Dyadic.InternalTree.Loom
