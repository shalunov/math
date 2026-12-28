import RelaySlotSound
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

def joinCode (V : ZFCModel.{0}) (Q x y z : V.obj) :=
  ∀ t, V.mem t z ↔ ∃ p, V.mem p Q ∧ (t = V.ordered x p ∨ t = V.ordered y p)

theorem dJoinCode (V : ZFCModel.{0}) (Q x y z : Nat) :
    V.D (fun s => joinCode V (s Q) (s x) (s y) (s z)) := by
  unfold joinCode
  int16410

theorem join_code (V : ZFCModel.{0}) (Q x y : V.obj) : ∃ z, joinCode V Q x y z := by
  obtain ⟨z,h⟩ := V.cartesian (V.pair x y) Q
  refine ⟨z,fun t => (h _).trans ?_⟩
  constructor
  · rintro ⟨b,p,i,j,rfl⟩
    rcases (V.laws.pair_spec _ _ _).mp i with rfl|rfl
    · exact ⟨p,j,.inl rfl⟩
    exact ⟨p,j,.inr rfl⟩
  rintro ⟨p,j,rfl|rfl⟩
  · exact ⟨x,p,(V.laws.pair_spec _ _ _).mpr (.inl rfl),j,rfl⟩
  exact ⟨y,p,(V.laws.pair_spec _ _ _).mpr (.inr rfl),j,rfl⟩

theorem joinCode.read (M : Presentation O) (g : Generic O G) (h : joinCode V M.carrier x y z) :
    g.name z = (extension M g).pair (g.name x) (g.name y) := by
  let E := extension M g
  apply E.laws.ext
  intro b
  refine (g.members _ _).trans (Iff.trans ?_ (E.laws.pair_spec _ _ _).symm)
  constructor
  · rintro ⟨a,p,_,r,rfl⟩
    obtain ⟨_,_,i|i⟩ := (h _).mp r
    · exact .inl (congrArg g.name (ordered_inj (M := V) i).1)
    exact .inr (congrArg g.name (ordered_inj (M := V) i).1)
  obtain ⟨p,i⟩ := (to_meets M g).inhabited
  have d := (M.valid _).mpr (g.valid _ i)
  rintro (rfl|rfl)
  · exact ⟨_,_,i,(h _).mpr ⟨p,d,.inl rfl⟩,rfl⟩
  exact ⟨_,_,i,(h _).mpr ⟨p,d,.inr rfl⟩,rfl⟩

def slotParam (V : ZFCModel.{0}) (Q x a z : V.obj) :=
  ∃ y b c, Checked V Q a y ∧ joinCode V Q x x b ∧ joinCode V Q x y c ∧ joinCode V Q b c z

theorem dSlotParam (V : ZFCModel.{0}) (Q x a z : Nat) :
    V.D (fun s => slotParam V (s Q) (s x) (s a) (s z)) := by
  unfold slotParam
  repeat first | apply dJoinCode | apply dChecked | apply D.both | apply D.some

theorem slot_param (V : ZFCModel.{0}) (Q x a : V.obj) : ∃ z, slotParam V Q x a z := by
  obtain ⟨y,h⟩ := labels_total V Q a
  obtain ⟨b,u⟩ := join_code V Q x x
  obtain ⟨c,v⟩ := join_code V Q x y
  obtain ⟨z,w⟩ := join_code V Q b c
  exact ⟨z,_,_,_,h,u,v,w⟩

theorem slotParam.read (M : Presentation O) (g : Generic O G) (h : slotParam V M.carrier x a z) :
    g.name z = (extension M g).ordered (g.name x) ((checkInclusion M g).j a) := by
  obtain ⟨_,_,_,i,j,l,m⟩ := h
  rw [m.read M g,j.read M g,l.read M g,←check_eq M g i]
  rfl

end IU13B2.Dyadic.InternalTree.Loom
