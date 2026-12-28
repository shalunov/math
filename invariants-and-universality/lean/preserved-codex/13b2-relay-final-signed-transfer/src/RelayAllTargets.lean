import RelayAllCones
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

def coversTargets (V : ZFCModel.{0}) (A R L p : V.obj) (G : Set V.obj) :=
  Hits V R L A G ∧ (∀ x ∈ G, ∀ y ∈ G, Bank13B2.common V R L x y) ∧
    ∃ x ∈ G, V.atPair L x p

theorem common_image (e : Inclusion V E) :
    Bank13B2.common E (e.j R) (e.j L) (e.j x) (e.j y) ↔ Bank13B2.common V R L x y := by
  constructor
  · rintro ⟨u,i,b,c⟩
    obtain ⟨_,m,rfl⟩ := (e.members _ _).mp i
    exact ⟨_,m,(e.graph _ _ _).mp b,(e.graph _ _ _).mp c⟩
  rintro ⟨_,m,b,c⟩
  exact ⟨_,(e.mem _ _).mpr m,(e.graph _ _ _).mpr b,(e.graph _ _ _).mpr c⟩

theorem target_match (b : targetList V A R L p B)
    (i : ∀ x ∈ I, V.mem x A ∧ V.mem x R)
    {F : Set E.obj} (m : ∀ y, y ∈ F ↔ ∃ x ∈ I, e.j x = y) :
    coversTargets V A R L p I ↔
      (∀ D, E.mem D (e.j B) → ∃ y ∈ F, E.mem y D) ∧
        (∀ x ∈ F, ∀ y ∈ F, Bank13B2.common E (e.j R) (e.j L) x y) := by
  constructor
  · rintro ⟨hit,c,⟨x,j,l⟩⟩
    constructor
    · intro D t
      obtain ⟨_,d,rfl⟩ := (e.members _ _).mp t
      rcases (b _).mp d with ⟨a,w⟩|k
      · obtain ⟨_,r,_,s⟩ := hit _ a w
        exact ⟨_,(m _).mpr ⟨_,r,rfl⟩,(e.mem _ _).mpr s⟩
      exact ⟨_,(m _).mpr ⟨_,j,rfl⟩,(e.mem _ _).mpr ((k _).mpr ⟨(i _ j).2,l⟩)⟩
    intro u g v h
    obtain ⟨_,t,rfl⟩ := (m _).mp g
    obtain ⟨_,r,rfl⟩ := (m _).mp h
    exact (common_image e).mpr (c _ t _ r)
  rintro ⟨d,c⟩
  have hit (X) (t : V.mem X B) : ∃ x ∈ I, V.mem x X := by
    obtain ⟨_,r,s⟩ := d _ ((e.mem _ _).mpr t)
    obtain ⟨_,a,rfl⟩ := (m _).mp r
    exact ⟨_,a,(e.mem _ _).mp s⟩
  refine ⟨?_,fun _ y _ z => (common_image e).mp (c _ ((m _).mpr ⟨_,y,rfl⟩) _
    ((m _).mpr ⟨_,z,rfl⟩)),?_⟩
  · intro D a w
    obtain ⟨_,l,h⟩ := hit _ ((b _).mpr (.inl ⟨a,w⟩))
    exact ⟨_,l,(i _ l).1,h⟩
  obtain ⟨D,k⟩ := V.cut R (push L (V.env p)) (fun s => V.atPair (s 1) (s 0) (s 2)) (by int16410)
  obtain ⟨_,r,s⟩ := hit _ ((b D).mpr (.inr k))
  exact ⟨_,r,((k _).mp s).2⟩

end IU13B2.Dyadic.InternalTree.Loom
