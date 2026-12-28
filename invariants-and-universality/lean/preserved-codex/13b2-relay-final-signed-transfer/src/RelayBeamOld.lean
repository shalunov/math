import RelayBeamNarrow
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


theorem fiber_image (d : Visible e G₀ I) :
    Fiber E (e.j i) (e.j Y) (SetOf E G₀) (e.j p) (e.j v) ↔ Fiber V i Y I p v := by
  unfold Fiber
  rw [e.mem,e.graph]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨x,j,l⟩
    obtain ⟨z,h,rfl⟩ := (d _).mp j
    exact ⟨_,h,(active_prefix_image e).mp l⟩
  exact fun ⟨_,t,n⟩ => ⟨_,(d _).mpr ⟨_,t,rfl⟩,prefix_image e n⟩

theorem shine_image (d : Visible e G₀ I) :
    shines E (e.j A) (e.j C₀) (e.j R) (e.j Z) (e.j i) (e.j n) (e.j p) (SetOf E G₀) ↔
      shines V A C₀ R Z i n p I := by
  constructor
  · rintro ⟨q,t,y,x,f,m,b⟩
    obtain ⟨q',a,rfl⟩ := (e.members _ _).mp t
    obtain ⟨x',u,rfl⟩ := (d _).mp f
    exact ⟨_,a,(e.graph _ _ _).mp y,_,u,(e.mem _ _).mp m,(wire_up e _ _ _ _ _).mp b⟩
  rintro ⟨_,a,y,_,t,m,b⟩
  exact ⟨_,(e.mem _ _).mpr a,(e.graph _ _ _).mpr y,_,(d _).mpr ⟨_,t,rfl⟩,
    (e.mem _ _).mpr m,(wire_up e _ _ _ _ _).mpr b⟩

theorem goal_dense (e : Inclusion V E) (d : DenseOn V P L D) :
    DenseOn E (e.j P) (e.j L) (e.j D) := by
  refine ⟨sub_image_of e d.1,?_⟩
  intro p i
  obtain ⟨x,u,rfl⟩ := (e.members _ _).mp i
  obtain ⟨_,b,m⟩ := d.2 _ u
  exact ⟨_,(e.mem _ _).mpr b,(e.graph _ _ _).mpr m⟩

end IU13B2.Dyadic.InternalTree.Loom
