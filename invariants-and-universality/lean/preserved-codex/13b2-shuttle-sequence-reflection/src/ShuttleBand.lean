import ShuttlePinSolution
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

structure Band (V : ZFCModel.{0}) (U A f i : V.obj) : Prop where
  inputs : Count V U
  size : Count V A
  root : V.mem i A
  row : ∀ x, V.mem x U → ∃ L K R g, Circuit V A L R g ∧
    ∀ u, V.atPair f x u ↔ u = description V A L K i

def Items (V : ZFCModel.{0}) (U A X : V.obj) :=
  ∀ p, V.mem p X ↔ (∃ n, V.mem n V.omega ∧ p = port V n) ∨
    (∃ n, V.mem n V.omega ∧ p = invert V n) ∨ (∃ x j, V.mem x U ∧ V.mem j A ∧ p = mask V x j)

theorem Band.items (b : Band V U A f i) : ∃ X, Count V X ∧ Items V U A X := by
  obtain ⟨T,t⟩ := V.cartesian U A
  obtain ⟨_,c,z⟩ := tag_set (refl_bound V V.omega) V.empty
  obtain ⟨_,m,w⟩ := tag_set (count_product t b.inputs b.size) V.one
  obtain ⟨_,v,u⟩ := tag_set (refl_bound V V.omega) V.two
  obtain ⟨_,a,d⟩ := count_union v m
  obtain ⟨X,y,q⟩ := count_union c a
  refine ⟨X,y,?_⟩
  intro p
  rw [q,z,d,w,u]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨j,l,rfl⟩
    obtain ⟨x,i,e,h,rfl⟩ := (t _).mp l
    exact ⟨x,i,e,h,rfl⟩
  exact fun ⟨_,_,l,r,o⟩ => ⟨_,(t _).mpr ⟨_,_,l,r,rfl⟩,o⟩

def PinWire (V : ZFCModel.{0}) (U A f i z o w Ω p q : V.obj) :=
  (∃ n, p = V.ordered z n ∧ q = V.ordered w n) ∨
  (∃ n, p = V.ordered w n ∧ q = V.ordered z n) ∨
  ∃ x j d L K a b u, d = V.ordered x j ∧ p = V.ordered o d ∧ V.mem x U ∧
    a = V.ordered A L ∧ b = V.ordered K i ∧ u = V.ordered a b ∧ V.atPair f x u ∧
    ((∃ n, V.mem n Ω ∧ V.atPair K j n ∧ q = V.ordered z n) ∨
      ∃ k r, V.mem k A ∧ V.atPair L j k ∧ r = V.ordered x k ∧ q = V.ordered o r)

def Pins (V : ZFCModel.{0}) (U i o p x : V.obj) :=
  V.mem x U ∧ ∃ r, r = V.ordered x i ∧ p = V.ordered o r

end IU13B2.Dyadic.InternalTree.Loom
