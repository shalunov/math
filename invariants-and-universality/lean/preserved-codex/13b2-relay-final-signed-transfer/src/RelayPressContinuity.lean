import RelayPressActual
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

theorem ActualRows.prior (t : ActualRows sys M₁ g₁ R Y D₁) (hc : CH V)
    {a x : (extension M₁ g₁).obj}
    (i : (extension M₁ g₁).mem a (extension M₁ g₁).omegaTwo)
    (cf : (extension M₁ g₁).Cofinality (extension M₁ g₁).omegaOne a)
    (z : (extension M₁ g₁).mem x ((extension M₁ g₁).app D₁ a)) :
    let E := extension M₁ g₁
    ∃ b, E.mem b a ∧ ∀ d, E.mem d a → E.sub b d → E.mem x (E.app D₁ d) := by
  let v := checkInclusion M₁ g₁
  rw [← full_omega_two sys hc M₁ g₁] at i
  obtain ⟨a,u,rfl⟩ := (v.members _ _).mp i
  obtain ⟨Q,c⟩ := cut_exists V P a
  have h := segment_generic sys.iter u c g₁
  let N := Cross.graph (cut_order sys.iter.orderOn c)
  obtain ⟨j,k,_⟩ := segment_inclusion M₁ g₁ N h
  rw [t.at_cut hc u c N h j k] at z
  obtain ⟨x,w,rfl⟩ := (j.members _ _).mp z
  have m := cof_from_above v u (full_omega_one sys M₁ g₁) cf
  obtain ⟨b,l,p⟩ := Rise.earlier sys M₁ g₁ t.cuts t.slot u m c N h j k w
  refine ⟨_,(v.mem _ _).mpr l,?_⟩
  intro d a₀ s
  obtain ⟨d,n,rfl⟩ := (v.members _ _).mp a₀
  have e := (v.mem _ _).mpr (V.laws.omegaTwo_spec.1.1.1 _ u _ n)
  rw [show v.j V.omegaTwo = _ from full_omega_two sys hc M₁ g₁] at e
  exact (t.rows.law _ e _).mpr (p _ n (fun _ y => (v.mem _ _).mp (s _ ((v.mem _ _).mpr y))))

theorem ActualRows.stationary (t : ActualRows sys M₁ g₁ R Y D₁) (hc : CH V)
    (c : Bank13B2.Club V B) :
    let E := extension M₁ g₁
    let v := checkInclusion M₁ g₁
    ∃ S, Stationary E S ∧
      ∀ a, E.mem a S → (∃ b, V.mem b B ∧ V.Cofinality V.omegaOne b ∧ v.j b = a) ∧
        ∀ x, E.mem x (E.app D₁ a) → ∃ b, E.mem b a ∧ E.mem x (E.app D₁ b) := by
  intro E v
  have e := IU13B1.Dom.club_image v (club_iff.mpr c)
  rw [show v.j V.omegaTwo = _ from full_omega_two sys hc M₁ g₁] at e
  obtain ⟨S,h,l⟩ := club_fiber (club_iff.mp e)
  refine ⟨S,h,?_⟩
  intro a i
  obtain ⟨m,u⟩ := l a i
  obtain ⟨b,w,rfl⟩ := (v.members _ _).mp m
  refine ⟨⟨b,w,cof_from_above v (c.sub _ w) (full_omega_one sys M₁ g₁) u,rfl⟩,?_⟩
  intro x f
  obtain ⟨d,p,q⟩ := t.prior hc (h.1 _ i) u f
  exact ⟨_,p,q d p (fun _ a => a)⟩

end IU13B2.Dyadic.InternalTree.Loom
