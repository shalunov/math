import WeftExceptionEvent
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

def correction (V : ZFCModel.{0}) (π A B Z : V.obj) :=
  BorelC V Z ∧ ∀ x y t, V.mem x (C V) → V.mem y (C V) → V.mem t (C V) →
    JoinBits V π x y t → (V.mem t Z ↔ V.mem x B ∧ V.atPair A x y)

theorem same_real (a : V.mem x (C V)) (b : V.mem y (C V))
    (h : ∀ i, V.mem i V.omega → (V.mem i x ↔ V.mem i y)) : x = y :=
  V.laws.ext _ _ fun _ => ⟨fun i => (h _ ((V.laws.power_spec _ _).mp a _ i)).mp i,
    fun i => (h _ ((V.laws.power_spec _ _).mp b _ i)).mpr i⟩

theorem correct_columns (d : Grid V π) (v : vertical V A) (c : Count V B) :
    ∃ Z, correction V π A B Z := by
  obtain ⟨f,a⟩ := playback V π V.empty
  obtain ⟨g,b⟩ := playback V π V.one
  obtain ⟨Z,w,q⟩ := exceptional_event v c a.1 b.1
  refine ⟨Z,w,?_⟩
  intro x y t m n u j
  have l := same_real (a.1.1.2 _ u).1 m fun _ i => (a.2 _ u _ i).trans (left_row d j i)
  have r := same_real (b.1.1.2 _ u).1 n fun _ i => (b.2 _ u _ i).trans (right_row d j i)
  simp only [q _ u,l,r]

def repaired (V : ZFCModel.{0}) (π Z x y : V.obj) :=
  ∃ t, V.mem t (C V) ∧ JoinBits V π x y t ∧ V.mem t Z

theorem repaired_iff (d : Grid V π) (c : correction V π A B Z)
    (a : V.mem x (C V)) (b : V.mem y (C V)) :
    repaired V π Z x y ↔ V.mem x B ∧ V.atPair A x y := by
  constructor
  · exact fun ⟨_,u,j,h⟩ => (c.2 _ _ _ a b u j).mp h
  intro h
  obtain ⟨_,t,j⟩ := join_bits d x y
  exact ⟨_,t,j,(c.2 _ _ _ a b t j).mpr h⟩

end IU13B2.Dyadic.InternalTree.Loom
