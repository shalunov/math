import RelayOffsetCover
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

def tailSlots (V : ZFCModel.{0}) (f p q : V.obj) :=
  (∀ t, V.mem t q → ∃ x v, t = V.ordered x v) ∧
    ∀ x v, V.atPair q x v ↔ V.mem x V.omegaTwo ∧ V.atPair p (V.app f x) v

theorem Offset.slots (d : Offset V a f) (p : V.obj) : ∃ q, tailSlots V f p q := by
  obtain ⟨H,t,m⟩ := ground_transitive_cover V p
  obtain ⟨q,l⟩ := V.relate V.omegaTwo H (push p (V.env f))
    (fun s => ∃ i, V.atPair (s 3) (s 0) i ∧ V.atPair (s 2) i (s 1)) (by int16410)
  change V.Rel V.omegaTwo H q (fun x v => ∃ i, V.atPair f x i ∧ V.atPair p i v) at l
  refine ⟨q,?_,?_⟩
  · intro z h
    obtain ⟨x,v,_,_,r⟩ := l.1 _ h
    exact ⟨x,v,r⟩
  intro x v
  constructor
  · intro h
    obtain ⟨_,_,i,j,b⟩ := l.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) b
    obtain ⟨_,u,w⟩ := (l.2 _ _ i j).mp h
    exact ⟨i,(map_at d.map u).symm ▸ w⟩
  rintro ⟨i,j⟩
  have e := (Fragment.components t (t _ m _ j)).2
  exact (l.2 _ _ i e).mpr ⟨_,(d.map.2 _ i).2,j⟩

theorem Offset.graph (d : Offset V a f) (h : graphCS V p) (l : tailSlots V f p q) :
    graphCS V q := by
  obtain ⟨_,w,S,_,b,m⟩ := h
  obtain ⟨B,r,t,eq⟩ := d.preimage b
  refine ⟨l.1,fun x v y i j => w _ _ _ ((l.2 _ _).mp i).2 ((l.2 _ _).mp j).2,B,r,t,?_⟩
  rintro x ⟨v,i⟩
  obtain ⟨j,k⟩ := (l.2 _ _).mp i
  exact (eq x).mpr ⟨j,m _ ⟨v,k⟩⟩

theorem Offset.prefix (d : Offset V a f) (j : V.mem i V.omegaTwo) (l : tailSlots V f p q)
    (v : Bank13B2.Prefix V p (V.app f i) x) (u : Bank13B2.Prefix V q i y) :
    tailSlots V f x y := by
  refine ⟨fun _ r => l.1 _ ((u _).mp r).1,?_⟩
  intro k z
  constructor
  · intro r
    obtain ⟨r₀,b,_,a₀,b₀⟩ := (u _).mp r
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) a₀
    obtain ⟨w,g⟩ := (l.2 _ _).mp r₀
    exact ⟨w,(v _).mpr ⟨g,_,_,rfl,d.strict j b₀⟩⟩
  rintro ⟨w,r⟩
  obtain ⟨g,_,_,a₀,b₀⟩ := (v _).mp r
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) a₀
  obtain ⟨b,e,n⟩ := ((d.row _ j _).mp b₀).resolve_left (d.after w)
  obtain rfl := d.unique _ _ (V.laws.omegaTwo_spec.1.1.1 _ j _ e) w n
  exact (u _).mpr ⟨(l.2 _ _).mpr ⟨w,g⟩,_,_,rfl,e⟩

end IU13B2.Dyadic.InternalTree.Loom
