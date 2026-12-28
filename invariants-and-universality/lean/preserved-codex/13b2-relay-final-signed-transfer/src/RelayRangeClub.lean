import RelayRangeTransfer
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

theorem ActualRows.rising (t : ActualRows sys M₁ g₁ R Y D₁) (hc : CH V) :
    risingRows (extension M₁ g₁) D₁ := by
  refine ⟨t.rows.graph,t.small hc,fun _ _ b i => t.monotone hc b i,?_⟩
  intro x h
  obtain ⟨a,j,u,_⟩ := t.eventual hc h
  exact ⟨_,j,u⟩

theorem ActualRows.choose_stage (t : ActualRows sys M₁ g₁ R Y D₁) (hc : CH V)
    (g : Grid V π) (c : Bank13B2.Club V B) (A : (extension M₁ g₁).obj) :
    let E := extension M₁ g₁
    let v := checkInclusion M₁ g₁
    ∃ a, V.mem a B ∧ V.Cofinality V.omegaOne a ∧
      (∀ mode β, transfer (classifies mode β) E D₁ (v.j π) A (v.j a)) ∧
      ∀ x, E.mem x (E.app D₁ (v.j a)) → ∃ b, E.mem b (v.j a) ∧ E.mem x (E.app D₁ b) := by
  intro E v
  obtain ⟨b,m,z⟩ := classifies.all E D₁ (v.j π) A (t.rising hc) (grid_up g v)
  have image := IU13B1.Dom.club_image v (club_iff.mpr c)
  rw [show v.j V.omegaTwo = _ from full_omega_two sys hc M₁ g₁] at image
  have e := club_iff.mp image
  obtain ⟨i,y,p,q⟩ := reflect_at e m
  obtain ⟨a,k,rfl⟩ := (v.members _ _).mp y
  refine ⟨_,k,cof_from_above v (c.sub _ k) (full_omega_one sys M₁ g₁) p,
    z _ (e.sub _ y) q,?_⟩
  intro x n
  obtain ⟨d,l,u⟩ := t.prior hc (e.sub _ y) p n
  exact ⟨d,l,u d l (fun _ i => i)⟩

end IU13B2.Dyadic.InternalTree.Loom
