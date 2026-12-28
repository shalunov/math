import RelayPressMonotone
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

variable {sys : System V P L T D₀ φ ψ}
    {M₁ : Presentation (internalOrder sys.iter.orderOn)} {g₁ : Generic (internalOrder sys.iter.orderOn) G}
    {D₁ : (extension M₁ g₁).obj}

theorem ActualRows.eventual (t : ActualRows sys M₁ g₁ R Y D₁) (hc : CH V)
    {x : (extension M₁ g₁).obj} (w : (extension M₁ g₁).mem x (C (extension M₁ g₁))) :
    let E := extension M₁ g₁
    ∃ b, E.mem b E.omegaTwo ∧ E.mem x (E.app D₁ b) ∧
      ∀ a, E.mem a E.omegaTwo → E.mem b a → E.mem x (E.app D₁ a) := by
  intro E
  let v := checkInclusion M₁ g₁
  obtain ⟨_,c⟩ := E.relate E.omegaOne (C E) (E.env x)
    (fun s => s 1 = s 2) (by int16410)
  obtain ⟨f,l,d⟩ := select c (fun _ _ => ⟨x,w,rfl⟩)
  obtain ⟨a,Q,u,_,k,h,j,o,_,_,_,g,z,rfl⟩ := bounded_stage sys hc M₁ g₁ l (IU13B1.Reflection.whole V)
  have i : E.mem (v.j a) E.omegaTwo :=
    (show v.j V.omegaTwo = E.omegaTwo from full_omega_two sys hc M₁ g₁) ▸ (v.mem _ _).mpr u
  have x₀ : E.mem x (E.app D₁ (v.j a)) := by
    rw [t.at_cut hc u k (Cross.graph _) h j o]
    let N := Cross.graph (cut_order sys.iter.orderOn k)
    let K := extension N h
    have y := K.laws.omegaOne_spec.2.1
    have op : j.j K.omegaOne = E.omegaOne :=
      (congrArg j.j (omega_one sys (.inl u) k N h).symm).trans ((o _).trans (full_omega_one sys M₁ g₁))
    have e : E.app (j.j g) (j.j K.omega) = x := d _ (op ▸ (j.mem _ _).mpr y)
    rw [←e,lift_app j z y]
    exact (j.mem _ _).mpr (z.2 _ y).1
  exact ⟨_,i,x₀,fun _ m e => t.monotone hc m e _ x₀⟩

theorem ActualRows.catch_pair (t : ActualRows sys M₁ g₁ R Y D₁) (hc : CH V)
    {x y X : (extension M₁ g₁).obj} (u : Bank13B2.unbounded (extension M₁ g₁) X)
    (s : (extension M₁ g₁).sub X (extension M₁ g₁).omegaTwo)
    (p : (extension M₁ g₁).mem x (C (extension M₁ g₁)))
    (q : (extension M₁ g₁).mem y (C (extension M₁ g₁))) :
    let E := extension M₁ g₁
    ∃ a, E.mem a X ∧ E.mem x (E.app D₁ a) ∧ E.mem y (E.app D₁ a) := by
  intro E
  obtain ⟨a,i,_,l⟩ := t.eventual hc p
  obtain ⟨b,j,_,m⟩ := t.eventual hc q
  obtain ⟨c,k,z,w⟩ := reach i j
  obtain ⟨d,v,h⟩ := u _ k
  have o := E.laws.omegaTwo_spec.1.1.2.1 _ (s _ v) _ h
  exact ⟨_,v,l _ (s _ v) (o _ z),m _ (s _ v) (o _ w)⟩

end IU13B2.Dyadic.InternalTree.Loom
