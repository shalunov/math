import RelayFullBounds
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

theorem pair_in (h : Universe V k χ H) (c : V.mem p H) (i : V.mem x H) (j : V.mem y H) :
    V.mem (rawPairName V p x y) H := h.pair (h.ordered i c) (h.ordered j c)

theorem ordered_in (h : Universe V k χ H) (c : V.mem p H) (i : V.mem x H)
    (j : V.mem y H) : V.mem (rawOrderedName V p x y) H :=
  pair_in h c (pair_in h c i i) (pair_in h c i j)

theorem pair_code (V : ZFCModel.{0}) (p x y z : Nat) :
    V.D (fun r => r z = rawPairName V (r p) (r x) (r y)) := by
  have w : V.D (fun r => ∃ a b, a = V.ordered (r x) (r p) ∧
      b = V.ordered (r y) (r p) ∧ r z = V.pair a b) := by int16410
  exact w.congr fun _ => by simp [rawPairName]

theorem ordered_code (V : ZFCModel.{0}) (p x y z : Nat) :
    V.D (fun r => r z = rawOrderedName V (r p) (r x) (r y)) := by
  have w : V.D (fun r => ∃ a b, a = rawPairName V (r p) (r x) (r x) ∧
      b = rawPairName V (r p) (r x) (r y) ∧ r z = rawPairName V (r p) a b) := by
    repeat first | apply pair_code | apply D.some | apply D.both
  exact w.congr fun _ => by simp [rawOrderedName]

theorem small_pair_set (h : Universe V k χ H) (c : V.mem p H)
    (i : V.mem x H) (j : V.mem y H) :
    ∃ S, V.mem S H ∧ ∀ a b, V.mem a x → V.mem b y → V.mem (rawOrderedName V p a b) S := by
  obtain ⟨T,t⟩ := V.cartesian x y
  have l := InternalTree.small_product h i j t
  obtain ⟨_,u⟩ := V.relate T H (V.env p)
    (fun s => ∃ a b, s 0 = V.ordered a b ∧ s 1 = rawOrderedName V (s 2) a b)
    (by apply D.some; apply D.some; apply D.both; apply D.orderedEq; apply ordered_code)
  obtain ⟨g,v,w⟩ := select u (by
    intro a m
    obtain ⟨a,b,e,f,rfl⟩ := (t _).mp m
    exact ⟨_,ordered_in h c (h.transitive _ i _ e) (h.transitive _ j _ f),_,_,rfl,rfl⟩)
  have sm := small_map h l v (fun _ z => (v.2 _ z).1)
  refine ⟨_,InternalTree.small_union h (InternalTree.small_union h sm),?_⟩
  intro a b e f
  have m := (product_entry t _ _).mpr ⟨e,f⟩
  obtain ⟨_,_,r,s⟩ := w _ m
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) r
  exact s ▸ second_bound (v.2 _ m).2

end IU13B2.Dyadic.InternalTree.Loom
