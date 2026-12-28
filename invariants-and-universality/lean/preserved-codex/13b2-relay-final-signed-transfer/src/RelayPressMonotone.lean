import RelayPressCommon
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

theorem ActualRows.monotone (t : ActualRows sys M₁ g₁ R Y D₁) (hc : CH V)
    {a b : (extension M₁ g₁).obj} (j : (extension M₁ g₁).mem b (extension M₁ g₁).omegaTwo)
    (h : (extension M₁ g₁).mem a b) :
    let E := extension M₁ g₁
    E.sub (E.app D₁ a) (E.app D₁ b) := by
  let v := checkInclusion M₁ g₁
  have i := (extension M₁ g₁).laws.omegaTwo_spec.1.1.1 _ j _ h
  have j' := j
  rw [← full_omega_two sys hc M₁ g₁] at j'
  obtain ⟨b,l,rfl⟩ := (v.members _ _).mp j'
  obtain ⟨a,k,rfl⟩ := (v.members _ _).mp h
  have m := V.laws.omegaTwo_spec.1.1.1 _ l _ k
  obtain ⟨Q,c⟩ := cut_exists V P a
  obtain ⟨N,d⟩ := cut_exists V P b
  have sub := cut_inside c d ((ord_mem V.laws.omegaTwo_spec.1.1 l).1 _ k)
  have w : Visible v (filterObj M₁ g₁) G := filter_mem _ _
  intro E x y
  obtain ⟨z,U,n,p⟩ := (at_stage t.cuts m c w (fun p m => g₁.valid p m) _).mp ((t.rows.law _ i _).mp y)
  obtain ⟨A,f⟩ := V.cut U (V.env Q)
    (fun s => ∃ a b, V.mem b (s 1) ∧ s 0 = V.ordered a b) (by int16410)
  change ∀ u, V.mem u A ↔ V.mem u U ∧ ∃ a b, V.mem b Q ∧ u = V.ordered a b at f
  apply (t.rows.law _ j _).mpr
  apply (at_stage t.cuts l d w (fun p m => g₁.valid p m) _).mpr
  refine ⟨z,A,(V.laws.power_spec _ _).mpr
    (fun _ a' => (V.laws.power_spec _ _).mp n _ ((f _).mp a').1),?_⟩
  intro a' i'
  rw [p _ i']
  constructor
  · rintro ⟨p,⟨r,l⟩,b⟩
    exact ⟨_,⟨r,sub _ l⟩,(f _).mpr ⟨b,_,_,l,rfl⟩⟩
  rintro ⟨p,⟨r,_⟩,b⟩
  obtain ⟨k,_,_,v,e⟩ := (f _).mp b
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  exact ⟨_,⟨r,v⟩,k⟩

end IU13B2.Dyadic.InternalTree.Loom
