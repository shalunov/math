import RelayRecordRestrict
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

def keepsSlots (V : ZFCModel.{0}) (G : Set V.obj) (R j : V.obj) :=
  ∀ i p v, V.mem i j → p ∈ G → V.atPair p i v → ∃ q, q ∈ segment V G R ∧ V.atPair q i v

theorem visible_cut (e : Inclusion V E) {B H : E.obj}
    (b : Visible e B G) (h : Visible e H (segment V G R)) (m : ∀ p ∈ G, V.mem p P)
    (c : Cut V P j R) : Cut E B (e.j j) H := by
  intro z
  rw [h,b]
  constructor
  · rintro ⟨p,⟨k,t⟩,rfl⟩
    exact ⟨⟨_,k,rfl⟩,(early_image e).mpr ((c _).mp t).2⟩
  rintro ⟨⟨p,k,rfl⟩,t⟩
  exact ⟨_,⟨k,(c _).mpr ⟨m _ k,(early_image e).mp t⟩⟩,rfl⟩

theorem observed_segment (e : Inclusion V E) {B H : E.obj}
    (b : Visible e B G) (h : Visible e H (segment V G R)) (m : ∀ p ∈ G, V.mem p P)
    (c : Cut V P j R) (o : V.Ordinal j) (d : keepsSlots V G R j) (u : V.mem i j)
    (y : E.obj) : observedAt E B (e.j i) y ↔ observedAt E H (e.j i) y := by
  refine observed_cut (visible_cut e b h m c) (ordinal_up e o) ((e.mem _ _).mpr u) ?_
  intro z v l n
  obtain ⟨p,k,rfl⟩ := (b _).mp l
  obtain ⟨w,rfl⟩ := original_end e n
  obtain ⟨q,x,t⟩ := d _ _ _ u k ((e.graph _ _ _).mp n)
  exact ⟨_,(h _).mpr ⟨_,x,rfl⟩,(e.graph _ _ _).mpr t⟩

theorem keeps_cut (it : Iteration V P L T D₀) (g : Generic (internalOrder it.orderOn) G)
    (j₀ : V.mem j V.omegaTwo) (c : Cut V P j R) : keepsSlots V G R j := by
  intro i p v y h u
  obtain ⟨q,l⟩ := prefix_exists V p j
  obtain ⟨m,z,_⟩ := it.projections.restrict _ j₀ _ _ (g.valid _ h) l
  exact ⟨q,⟨g.weaker _ h _ ⟨g.valid _ h,m,z⟩,(c _).mpr ⟨m,prefix_early l⟩⟩,
    (restrict_pair l _ _).mpr ⟨u,y⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
