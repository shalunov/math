import RelayLightCandidate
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

structure Fixtures (V : ZFCModel.{0}) (P L k S : V.obj) : Prop where
  charts : ∃ φ θ ζ π Γ, Describes Condition φ ∧ Encodes θ Printed ∧ Encodes ζ Rise.Light ∧
    Grid V π ∧ Workbook V φ θ P L π k Γ ∧ Watcher V ζ π Γ P S

def readSignal (d : Cross.Stage V P L T D₀ X Y i) (k S : V.obj) :=
  ∀ {G}, ∀ g : Generic (internalOrder d.it.orderOn) G,
    let e := checkInclusion d.site (d.before g)
    ∀ p u, Fiber V i Y (segment V G X) p u → ∀ n, V.mem n V.omega →
      (MarkStem (d.world g) (e.j k) ((d.before g).name u) (e.j n) ↔
        ∃ y ∈ segment V G X, Wire V S i n p y)

theorem Watcher.shows (w : Watcher V ζ π Γ Q S)
    (m : V.mem i V.omegaTwo) (n₀ : V.mem n V.omega)
    (b : V.mem p Q) (t : V.mem y Q)
    (h : V.atPair p i u) (r : ∀ x, V.atPair p i x → x = u) :
    Wire V S i n p y ↔
      ∃ a, V.mem a V.omega ∧ Position V π V.empty V.empty V.empty n a ∧ Yes V ζ Γ i u a y := by
  obtain ⟨_,_,f,g,v⟩ := w
  have e := v.2 _ _ ((product_entry f _ _).mpr ⟨m,n₀⟩) ((product_entry g _ _).mpr ⟨b,t⟩)
  constructor
  · rintro ⟨_,_,rfl,rfl,z⟩
    obtain ⟨_,_,_,_,x,a,t₀,t₁,t₂,c⟩ := e.mp z
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t₀
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t₁
    exact ⟨a,r x t₂ ▸ c⟩
  rintro ⟨a,c⟩
  exact ⟨_,_,rfl,rfl,e.mpr ⟨_,_,_,_,_,_,rfl,rfl,h,c⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
