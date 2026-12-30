import RelaySquareWorld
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

def bitLess (V : ZFCModel.{0}) (o x y : V.obj) :=
  ∃ i, V.mem i o ∧ MatchesWord V x y i ∧ ¬V.mem i x ∧ V.mem i y

def bitNext (V : ZFCModel.{0}) (o x y : V.obj) :=
  ∃ i, V.mem i o ∧ MatchesWord V x y i ∧ ¬V.mem i x ∧ V.mem i y ∧
    ∀ j, V.mem j o → V.mem i j → V.mem j x ∧ ¬V.mem j y

def twinBit (V : ZFCModel.{0}) (o x y : V.obj) :=
  x = y ∨ bitNext V o x y ∨ bitNext V o y x

theorem same_bits (m : V.mem x (C V)) (n : V.mem y (C V))
    (e : MatchesWord V x y V.omega) : x = y :=
  V.laws.ext _ _ (fun _ => ⟨fun t => (e _ ((V.laws.power_spec _ _).mp m _ t)).mp t,
    fun t => (e _ ((V.laws.power_spec _ _).mp n _ t)).mpr t⟩)

theorem bits_refl (V : ZFCModel.{0}) (x k : V.obj) : MatchesWord V x x k := fun _ _ => Iff.rfl

theorem bits_symm (p : MatchesWord V x y k) : MatchesWord V y x k := fun _ h => (p _ h).symm

theorem bits_trans (p : MatchesWord V x y k) (q : MatchesWord V y z k) :
    MatchesWord V x z k := fun _ h => (p _ h).trans (q _ h)

theorem bitLess.trans (p : bitLess V V.omega x y) (q : bitLess V V.omega y z) :
    bitLess V V.omega x z := by
  obtain ⟨i,a,b,c,d⟩ := p
  obtain ⟨j,l,m,n,o⟩ := q
  rcases V.omega_ord.2.2 _ _ a l with rfl|e|e
  · exact (n d).elim
  · exact ⟨i,a,bits_trans b (InternalTree.shrink m (InternalTree.left l e)),c,(m _ e).mp d⟩
  exact ⟨j,l,bits_trans (InternalTree.shrink b (InternalTree.left a e)) m,mt (b _ e).mp n,o⟩

theorem bitLess.irrefl (p : bitLess V V.omega x x) : False := by
  obtain ⟨_,_,_,a,b⟩ := p
  exact a b

theorem bitLess.asymm (p : bitLess V V.omega x y) : ¬bitLess V V.omega y x :=
  fun q => (p.trans q).irrefl

theorem bit_compare (m : V.mem x (C V)) (n : V.mem y (C V)) :
    x = y ∨ bitLess V V.omega x y ∨ bitLess V V.omega y x := by
  obtain ⟨A,h⟩ := V.cut V.omega (push x (V.env y))
    (fun s => ¬ (V.mem (s 0) (s 1) ↔ V.mem (s 0) (s 2))) (by int16410)
  change ∀ i, V.mem i A ↔ V.mem i V.omega ∧ ¬(V.mem i x ↔ V.mem i y) at h
  by_cases z : A = V.empty
  · exact .inl (same_bits m n fun i b => Classical.byContradiction
      fun w => V.laws.empty_spec i (z ▸ (h _).mpr ⟨b,w⟩))
  obtain ⟨i,v,l⟩ := V.laws.foundation A z
  obtain ⟨b,r⟩ := (h _).mp v
  have a : MatchesWord V x y i := fun j e => Classical.byContradiction fun w =>
    l _ e ((h _).mpr ⟨V.omega_ord.1 _ b _ e,w⟩)
  by_cases c : V.mem i x
  · exact .inr (.inr ⟨i,b,bits_symm a,fun e => r (iff_of_true c e),c⟩)
  exact .inr (.inl ⟨i,b,a,c,Classical.byContradiction fun e => r (iff_of_false c e)⟩)

end IU13B2.Dyadic.InternalTree.Loom
