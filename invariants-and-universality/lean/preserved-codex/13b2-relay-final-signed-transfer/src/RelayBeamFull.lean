import RelayLightAmbient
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

variable {d : Cross.Stage V P L T D₀ X Y i}
variable {θ ζ : Formula} {Γ : V.obj}

theorem all_sheet (g : Generic (internalOrder d.it.orderOn) G)
    {W : Stock (d.world g)} (t : DyadicTables T D₀ i d.site (d.before g) W)
    (h : Rise.Sheet V i Y Y Y N) (x : (d.world g).obj) (m : Triple W x) :
    (d.world g).mem x ((d.before g).name N) := by
  obtain ⟨v,a,rfl⟩ := t.full _ m
  obtain ⟨_,l,_⟩ := id a
  obtain ⟨y,b,_,r⟩ := d.insert_at g l a
  obtain ⟨p,j,k,z,u⟩ := append_value d.it d.here ((d.left _).mp b.2).1 ((d.left _).mp b.2).2 r
  have w := (d.right _).mpr ⟨j,k⟩
  exact (Rise.points d.site (d.before g) h _).mpr ⟨p,_,_,⟨w,w,w,u,z⟩,b,rfl⟩

theorem full_cover (g : Generic (internalOrder d.it.orderOn) G)
    {W : Stock (d.world g)} (t : DyadicTables T D₀ i d.site (d.before g) W)
    (h : Rise.Sheet V i Y Y Y N) {H : (d.world g).obj} (u : HighEnough (d.world g) H) :
    coverHere (d.world g) H (d.world g).omega (d.world g).empty ((d.before g).name N) := by
  intro X j s x b w
  obtain rfl := (real_unique u.algebra u.subsets u.omega j s).symm
  exact all_sheet g t h _ ((full_valid W u.algebra u.subsets j b).mp w)

end IU13B2.Dyadic.InternalTree.Loom
