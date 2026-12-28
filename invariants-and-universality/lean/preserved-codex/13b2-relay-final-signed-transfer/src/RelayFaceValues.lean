import RelayFaceGraph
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

def face (s : Cross.Stage V P L T D₀ Q R a)
    (g : Generic (internalOrder s.it.orderOn) G) (p y : (s.world g).obj) :=
  exposedValue (s.world g) ((checkInclusion s.site (s.before g)).j a)
    (filterObj s.site (s.before g)) p y

theorem face_iff (s : Cross.Stage V P L T D₀ Q R a)
    (g : Generic (internalOrder s.it.orderOn) G) {X : (s.world g).obj}
    (w : Residual V R a (segment V G Q) (checkInclusion s.site (s.before g)) X)
    {p y : (s.world g).obj} :
    (s.world g).mem p X ∧ face s g p y ↔
      ∃ q v, Fiber V a R (segment V G Q) q v ∧
        (checkInclusion s.site (s.before g)).j q = p ∧ (s.before g).name v = y := by
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨q,⟨b,v⟩,rfl⟩ := (w _).mp m
    obtain ⟨t,j,l⟩ := (exposed_read s.site (s.before g)
      ((s.it.conditions _).mp ((s.right _).mp b).1).1).mp h
    exact ⟨q,t,⟨b,j,v⟩,rfl,l⟩
  rintro ⟨q,v,⟨b,j,d⟩,rfl,rfl⟩
  exact ⟨(w.old q).mpr ⟨b,d⟩,(exposed_read s.site (s.before g)
      ((s.it.conditions _).mp ((s.right _).mp b).1).1).mpr ⟨v,j,rfl⟩⟩

theorem face_total (s : Cross.Stage V P L T D₀ Q R a)
    (g : Generic (internalOrder s.it.orderOn) G) {X : (s.world g).obj}
    (w : Residual V R a (segment V G Q) (checkInclusion s.site (s.before g)) X)
    (W : Stock (s.world g)) (tab : DyadicTables T D₀ a s.site (s.before g) W) :
    (∀ p y, (s.world g).mem p X → face s g p y → Triple W y) ∧
    (∀ p x y, (s.world g).mem p X → face s g p x → face s g p y → x = y) ∧
    (∀ y, Triple W y → ∃ p, (s.world g).mem p X ∧ face s g p y) := by
  refine ⟨?_,?_,?_⟩
  · intro p y i h
    obtain ⟨q,v,b,rfl,rfl⟩ := (face_iff s g w).mp ⟨i,h⟩
    exact tab.names v (Rise.permit s b)
  · intro p x y i h k
    obtain ⟨q,v,b,rfl,rfl⟩ := (face_iff s g w).mp ⟨i,h⟩
    obtain ⟨r,z,d,j,rfl⟩ := (face_iff s g w).mp ⟨i,k⟩
    obtain rfl := (checkInclusion s.site (s.before g)).inj _ _ j
    exact congrArg (s.before g).name (Rise.functional s b.1 b.2.1 d.2.1)
  intro y h
  obtain ⟨v,⟨p,j,m⟩,rfl⟩ := tab.full y h
  obtain ⟨b,c⟩ := (s.left _).mp j.2
  obtain ⟨q,u,e,t,k⟩ := append_value s.it s.here b c m
  exact ⟨_,(face_iff s g w).mpr ⟨q,v,⟨(s.right _).mpr ⟨u,e⟩,k,p,j,t⟩,rfl,rfl⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
