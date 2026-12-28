import RelaySeparateTrails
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

theorem tangled.bit (h : tangled V S U X) (s : SigmaC V S) (n : V.obj) :
    ∃ Y, V.sub Y U ∧ tangled V S Y X ∧ ∀ x y, V.mem x Y → V.mem y Y → (V.mem n x ↔ V.mem n y) := by
  obtain ⟨_,r⟩ := V.relate V.omega U (push V.empty (V.env n))
    (fun z => z 0 = z 2 ↔ V.mem (z 3) (z 1)) (by int16410)
  change V.Rel V.omega U _ (fun j x => j = V.empty ↔ V.mem n x) at r
  obtain ⟨_,Y,_,a,p,q⟩ := h.pick s r (by
    intro x _
    by_cases b : V.mem n x
    · exact ⟨_,V.laws.infinity.1.1,iff_of_true rfl b⟩
    exact ⟨_,V.laws.infinity.1.2 _ V.laws.infinity.1.1,iff_of_false (Ne.symm (zero_ne_one V)) b⟩)
  exact ⟨Y,p,a,fun _ _ i j => (q _ i).symm.trans (q _ j)⟩

def tighten (V : ZFCModel.{0}) (π f n p q : V.obj) :=
  ∃ i U j Y, p = V.ordered i U ∧ q = V.ordered j Y ∧ V.sub Y U ∧
    (∀ x, V.mem x Y → ∃ t, V.atPair f x t ∧ Bit V π t i j) ∧
    ∀ x y, V.mem x Y → V.mem y Y → (V.mem n x ↔ V.mem n y)

def linked (V : ZFCModel.{0}) (o π S f g p q : V.obj) :=
  ∃ i U j X, p = V.ordered i U ∧ q = V.ordered j X ∧
    pointed V o π f i U ∧ pointed V o π g j X ∧ tangled V S U X

theorem linked.more (h : linked V V.omega π S f g p q) (s : SigmaC V S)
    (a : V.Product V.omega (V.power (C V)) A) (m : V.mem p A) (l : V.mem q A) (n : V.obj) :
    ∃ p' q', V.mem p' A ∧ V.mem q' A ∧ linked V V.omega π S f g p' q' ∧
      tighten V π f n p p' ∧ tighten V π g n q q' := by
  obtain ⟨i,U,j,X,rfl,rfl,b,c,d⟩ := h
  have u := (V.laws.power_spec _ _).mp ((product_entry a _ _).mp m).2
  have x := (V.laws.power_spec _ _).mp ((product_entry a _ _).mp l).2
  obtain ⟨i',Y,y,z,k,t⟩ := d.follow s b
  obtain ⟨Y',w,h₁,v⟩ := z.bit s n
  have e : V.sub Y' (C V) := fun _ o => u _ (y _ (w _ o))
  obtain ⟨j',Z,r,h₂,o,a₁⟩ := (h₁.swap s e).follow s c
  obtain ⟨Z',r',h₃,v'⟩ := h₂.bit s n
  have e' : V.sub Z' (C V) := fun _ q => x _ (r _ (r' _ q))
  refine ⟨_,_,(product_entry a _ _).mpr ⟨k.1,(V.laws.power_spec _ _).mpr e⟩,
    (product_entry a _ _).mpr ⟨o.1,(V.laws.power_spec _ _).mpr e'⟩,
    ⟨_,_,_,_,rfl,rfl,k.down w,o.down r',h₃.swap s e'⟩,?_,?_⟩
  · exact ⟨_,_,_,_,rfl,rfl,fun _ p => y _ (w _ p),fun _ p => t _ (w _ p),v⟩
  exact ⟨_,_,_,_,rfl,rfl,fun _ p => r _ (r' _ p),fun _ p => a₁ _ (r' _ p),v'⟩

end IU13B2.Dyadic.InternalTree.Loom
