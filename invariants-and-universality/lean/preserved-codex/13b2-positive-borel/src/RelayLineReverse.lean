import RelayLineClamp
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

def inverts (V : ZFCModel.{0}) (o x y : V.obj) :=
  ∀ i, V.mem i y ↔ V.mem i o ∧ ¬V.mem i x

theorem inverts.exists (V : ZFCModel.{0}) (x : V.obj) : ∃ y, inverts V V.omega x y :=
  V.cut V.omega (V.env x) (fun s => ¬ V.mem (s 0) (s 1)) (by int16410)

theorem inverts.real (h : inverts V V.omega x y) : V.mem y (C V) :=
  (V.laws.power_spec _ _).mpr (fun _ m => ((h _).mp m).1)

theorem inverts.first (h : inverts V V.omega V.empty y) : y = V.omega :=
  V.laws.ext _ _ (fun i => (h _).trans (and_iff_left (V.laws.empty_spec i)))

theorem inverts.last (h : inverts V V.omega V.omega y) : y = V.empty :=
  V.laws.ext _ _ (fun i => iff_of_false (fun m => ((h i).mp m).2 ((h i).mp m).1) (V.laws.empty_spec _))

theorem inverts.prefix (h : inverts V V.omega x y) (p : inverts V V.omega t u)
    (w : MatchesWord V x t k) : MatchesWord V y u k :=
  fun i m => (h _).trans ((and_congr_right fun _ => not_congr (w i m)).trans (p _).symm)

theorem inverts.adjacent (h : inverts V V.omega x y) (p : inverts V V.omega t u)
    (w : bitNext V V.omega x t) : bitNext V V.omega u y := by
  obtain ⟨i,m,l,a,b,f⟩ := w
  refine ⟨_,m,p.prefix h (bits_symm l),fun e => ((p i).mp e).2 b,(h _).mpr ⟨m,a⟩,?_⟩
  intro j n k
  exact ⟨(p _).mpr ⟨n,(f _ n k).2⟩,fun m => ((h _).mp m).2 (f _ n k).1⟩

def arcBits (V : ZFCModel.{0}) (o a b t z : V.obj) :=
  (¬bitLess V o b a ∧ clampBits V o a b t z) ∨
    (bitLess V o b a ∧ ∃ u, inverts V o t u ∧ clampBits V o b a u z)

theorem dArcBits (V : ZFCModel.{0}) (o a b t z : Nat) :
    V.D (fun s => arcBits V (s o) (s a) (s b) (s t) (s z)) := by
  unfold arcBits inverts clampBits insideBits bitLess MatchesWord
  int16410

theorem arcBits.make (p : V.mem a (C V)) (q : V.mem b (C V)) (r : V.mem t (C V)) :
    ∃ z, V.mem z (C V) ∧ arcBits V V.omega a b t z := by
  by_cases d : bitLess V V.omega b a
  · obtain ⟨u,h⟩ := inverts.exists V t
    obtain ⟨_,m,k⟩ := clampBits.exists V q p h.real
    exact ⟨_,m,.inr ⟨d,u,h,k⟩⟩
  obtain ⟨_,m,k⟩ := clampBits.exists V p q r
  exact ⟨_,m,.inl ⟨d,k⟩⟩

theorem arcBits.first (h : arcBits V V.omega a b V.empty y) (p : V.mem a (C V)) : y = a := by
  rcases h with ⟨_,w⟩|⟨_,_,q,t⟩
  · exact w.left p
  rw [q.first] at t
  exact t.right p

theorem arcBits.last (h : arcBits V V.omega a b V.omega y) (p : V.mem b (C V)) : y = b := by
  rcases h with ⟨_,w⟩|⟨_,_,q,t⟩
  · exact w.right p
  rw [q.last] at t
  exact t.left p

end IU13B2.Dyadic.InternalTree.Loom
