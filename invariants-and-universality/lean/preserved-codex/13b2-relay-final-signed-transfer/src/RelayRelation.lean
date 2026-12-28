import RelayDiagram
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

def selectedRows (V : ZFCModel.{0}) (R F x y : V.obj) :=
  ∃ i t, i = V.ordered x y ∧ V.mem t F ∧ V.atPair R i t

theorem dSelectedRows (V : ZFCModel.{0}) (R F x y : Nat) :
    V.D (fun s => selectedRows V (s R) (s F) (s x) (s y)) := by
  unfold selectedRows
  repeat first | apply D.some | apply D.both | apply D.orderedEq | apply D.atom | apply D.atPair

theorem selected_rows_iff (h : NameSlice M H A U f forms G)
    (vis : Visible e G₀ (ownFilter V A f G))
    (r : agreementTable V A f M.edges R) (m : V.mem x A) (n : V.mem y A) :
    selectedRows E (e.j R) G₀ (collapsed e f x) (collapsed e f y) ↔ locallySame M G x y := by
  have row {p} (l : V.mem p A) :
      E.atPair (e.j R) (E.ordered (collapsed e f x) (collapsed e f y)) (collapsed e f p) ↔
        Bisim V M.edges p x y := by
    unfold collapsed
    rw [← e.ordered,e.graph,r _ _ _ m n l]
  constructor
  · rintro ⟨_,_,rfl,k,u⟩
    obtain ⟨_,⟨_,l,d,rfl⟩,rfl⟩ := (vis _).mp k
    exact ⟨_,d,(row l).mp u⟩
  rintro ⟨_,d,t⟩
  have l := (h.gen.inside _ d).1
  exact ⟨_,_,rfl,(vis _).mpr ⟨_,(own_iff h.c l).mpr d,rfl⟩,(row l).mpr t⟩

def valueMismatch (V : ZFCModel.{0}) (U R F v x : V.obj) :=
  ∃ y a b, V.mem y U ∧ V.atPair v x a ∧ V.atPair v y b ∧
    ¬ (selectedRows V R F x y ↔ a = b)

theorem dValueMismatch (V : ZFCModel.{0}) (U R F v x : Nat) :
    V.D (fun s => valueMismatch V (s U) (s R) (s F) (s v) (s x)) := by
  unfold valueMismatch
  repeat first | apply dSelectedRows | apply D.some | apply D.both | apply D.atPair
               | apply D.neg | apply D.iff | apply D.atom | apply D.equal

end IU13B2.Dyadic.InternalTree.Loom
