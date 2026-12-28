import RelayChildren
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

def collapsed (e : Inclusion V E) (f x : V.obj) : E.obj := e.j (V.app f x)

theorem collapse_cover (d : Collapse V H A U f forms) (e : Inclusion V E) {u : E.obj} :
    E.mem u (e.j U) ↔ ∃ x, V.mem x A ∧ collapsed e f x = u := by
  constructor
  · intro a
    obtain ⟨v,m,rfl⟩ := (e.members _ _).mp a
    obtain ⟨x,i,rfl⟩ := d.maps.2 _ m
    exact ⟨_,i,rfl⟩
  rintro ⟨_,i,rfl⟩
  exact (e.mem _ _).mpr (d.maps.1.2 _ i).1

theorem collapse_live (d : Collapse V H A U f forms)
    (vis : Visible e G₀ (ownFilter V A f G)) (h : LocalFilter V P L A G)
    (m : V.mem x A) (i : V.mem a A) :
    Read.Live E G₀ (collapsed e f x) (collapsed e f a) ↔ localChild V G x a := by
  constructor
  · rintro ⟨t,k,b⟩
    obtain ⟨_,⟨p,c,r,rfl⟩,rfl⟩ := (vis _).mp k
    exact ⟨_,r,(d.graph_entry m i c).mp ((e.graph _ _ _).mp b)⟩
  rintro ⟨t,k,b⟩
  have c := (h.inside _ k).1
  exact ⟨_,(vis _).mpr ⟨_,(own_iff d c).mpr k,rfl⟩,
    (e.graph _ _ _).mpr ((d.graph_entry m i c).mpr b)⟩

theorem collapse_rule (d : Collapse V H A U f forms)
    (vis : Visible e G₀ (ownFilter V A f G)) (h : LocalFilter V P L A G)
    {R v : E.obj} (u : Read.Evaluation E (e.j U) G₀ R v) (m : V.mem x A) (z : E.obj) :
    E.mem z (E.app v (collapsed e f x)) ↔
      ∃ a, V.mem a A ∧ localChild V G x a ∧ E.app v (collapsed e f a) = z := by
  have i := (collapse_cover d e).mpr ⟨_,m,rfl⟩
  rw [u.rule _ i]
  constructor
  · rintro ⟨w,r,k⟩
    obtain ⟨a,n,rfl⟩ := (collapse_cover d e).mp (Read.stays u.trans i r)
    exact ⟨a,n,(collapse_live d vis h m n).mp r,k⟩
  rintro ⟨a,n,r,k⟩
  exact ⟨_,(collapse_live d vis h m n).mpr r,k⟩

end IU13B2.Dyadic.InternalTree.Loom
