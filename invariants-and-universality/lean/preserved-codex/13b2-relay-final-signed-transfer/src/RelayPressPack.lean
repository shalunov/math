import RelayPressGridCode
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

open IU13B1.Reflection

theorem join_agree (d : Grid V π) (h : JoinBits V π x y t) (k : JoinBits V π u v t)
    (x₀ : V.mem x (C V)) (y₀ : V.mem y (C V)) (u₀ : V.mem u (C V)) (v₀ : V.mem v (C V)) :
    x = u ∧ y = v := by
  have same {x u} (a : V.mem x (C V)) (b : V.mem u (C V))
      (i : ∀ n, V.mem n V.omega → (V.mem n x ↔ V.mem n u)) : x = u :=
    V.laws.ext _ _ (fun n => ⟨fun m => (i _ ((V.laws.power_spec _ _).mp a _ m)).mp m,
      fun m => (i _ ((V.laws.power_spec _ _).mp b _ m)).mpr m⟩)
  exact ⟨same x₀ u₀ (fun _ i => (left_row d h i).symm.trans (left_row d k i)),
    same y₀ v₀ (fun _ i => (right_row d h i).symm.trans (right_row d k i))⟩

theorem join_above (e : Inclusion V E) (d : Grid V π) (h : JoinBits V π x y t) (k : V.mem t (C V)) :
    JoinBits E (e.j π) (e.j x) (e.j y) (e.j t) := by
  obtain ⟨u,w,l⟩ := join_bits (grid_up d e) (e.j x) (e.j y)
  rwa [join_commutes e h k l w]

def packedTests (V : ZFCModel.{0}) (π d z a b t : V.obj) :=
  Grid V d ∧ V.mem z (C V) ∧ V.mem a (C V) ∧ V.mem b (C V) ∧ V.mem t (C V) ∧
    ∃ r u v, V.mem r (C V) ∧ V.mem u (C V) ∧ V.mem v (C V) ∧ gridBits V π d r ∧
      JoinBits V π r z u ∧ JoinBits V π a b v ∧ JoinBits V π u v t

theorem packedTests.exists_code (g : Grid V π) (h : Grid V d) (x : V.mem z (C V))
    (y : V.mem a (C V)) (w : V.mem b (C V)) : ∃ t, packedTests V π d z a b t := by
  obtain ⟨r,m,l⟩ := gridBits.write g d
  obtain ⟨u,k,e⟩ := join_bits g r z
  obtain ⟨v,p,q⟩ := join_bits g a b
  obtain ⟨t,i,j⟩ := join_bits g u v
  exact ⟨t,h,x,y,w,i,r,u,v,m,k,p,l,e,q,j⟩

theorem packedTests.up (e : Inclusion V E) (f : Grid V π) (h : packedTests V π d z a b t) :
    packedTests E (e.j π) (e.j d) (e.j z) (e.j a) (e.j b) (e.j t) := by
  obtain ⟨g,x,y,w,i,r,u,v,m,k,p,l,h,q,j⟩ := h
  exact ⟨grid_up g e,old_real e x,old_real e y,old_real e w,old_real e i,_,_,_,old_real e m,
    old_real e k,old_real e p,l.above e,join_above e f h k,join_above e f q p,join_above e f j i⟩

theorem packedTests.unique (f : Grid V π) (h : packedTests V π d z a b t)
    (m : packedTests V π g x i j t) : d = g ∧ z = x ∧ a = i ∧ b = j := by
  obtain ⟨p,x,y,w,_,r,u,v,l,h,k,c,e,q,h₀⟩ := h
  obtain ⟨p',x',y',w',_,r',u',v',l',h',k',c',e',q',h₁⟩ := m
  obtain ⟨rfl,rfl⟩ := join_agree f h₀ h₁ h k h' k'
  obtain ⟨rfl,rfl⟩ := join_agree f e e' l x l' x'
  exact ⟨gridBits.unique f p p' c c',rfl,join_agree f q q' y w y' w'⟩

end IU13B2.Dyadic.InternalTree.Loom
