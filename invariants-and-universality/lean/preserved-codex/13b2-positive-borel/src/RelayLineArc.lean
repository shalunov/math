import RelayLineReverse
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

theorem arcBits.near (h : arcBits V V.omega a b t x) (p : V.mem a (C V)) (q : V.mem b (C V))
    (m : V.mem x (C V)) (n : V.mem k V.omega) (l : MatchesWord V z a k) (r : MatchesWord V z b k) :
    MatchesWord V z x k := by
  rcases h with ⟨d,w⟩|⟨d,_,_,w⟩
  · exact bits_trans l ((w.inside d).prefix p m (bits_trans (bits_symm l) r) n)
  exact bits_trans r ((w.inside d.asymm).prefix q m (bits_trans (bits_symm r) l) n)

theorem arcBits.prefix (h : arcBits V V.omega a b t x) (c : arcBits V V.omega a b u y)
    (p : V.mem t (C V)) (q : V.mem u (C V)) (e : V.mem x (C V)) (w : V.mem y (C V))
    (m : V.mem k V.omega) (r : MatchesWord V t u k) : MatchesWord V x y k := by
  rcases h with ⟨d,l⟩|⟨d,_,i,l⟩ <;> rcases c with ⟨d',j⟩|⟨d',_,i',j⟩
  · exact l.prefix j d p q e w m r
  · exact (d d').elim
  · exact (d' d).elim
  exact l.prefix j d.asymm i.real i'.real e w m (i.prefix i' r)

theorem arcBits.adjacent (h : arcBits V V.omega a b t x) (c : arcBits V V.omega a b u y)
    (p : V.mem t (C V)) (q : V.mem u (C V)) (e : V.mem x (C V)) (w : V.mem y (C V))
    (r : bitNext V V.omega t u) : twinBit V V.omega x y := by
  rcases h with ⟨d,l⟩|⟨d,_,i,l⟩ <;> rcases c with ⟨d',j⟩|⟨d',_,i',j⟩
  · exact l.adjacent j d p q e w r
  · exact (d d').elim
  · exact (d' d).elim
  exact (j.adjacent l d.asymm i'.real i.real w e (i.adjacent i' r)).symm

def gap (V : ZFCModel.{0}) (o c O x k : V.obj) :=
  V.mem k o ∧ (∀ y, V.mem y c → MatchesWord V x y k → V.mem y O) ∧
    ∀ j, V.mem j k → ¬∀ y, V.mem y c → MatchesWord V x y j → V.mem y O

theorem gap.exists (p : COpen V A) (m : V.mem x A) :
    ∃ k, gap V V.omega (C V) A x k := by
  obtain ⟨B,b⟩ := V.cut V.omega (push (C V) (push A (V.env x)))
    (fun s => ∀ y, V.mem y (s 1) → MatchesWord V (s 3) y (s 0) → V.mem y (s 2))
    (by unfold MatchesWord; int16410)
  change ∀ k, V.mem k B ↔ V.mem k V.omega ∧ ∀ y, V.mem y (C V) → MatchesWord V x y k → V.mem y A at b
  obtain ⟨j,o,e⟩ := p.2 _ m
  obtain ⟨k,z,t⟩ := V.laws.foundation B (fun a => V.laws.empty_spec _ (a ▸ (b _).mpr ⟨o,e⟩))
  obtain ⟨u,v⟩ := (b _).mp z
  exact ⟨k,u,v,fun _ n w => t _ n ((b _).mpr ⟨V.omega_ord.1 _ u _ n,w⟩)⟩

end IU13B2.Dyadic.InternalTree.Loom
