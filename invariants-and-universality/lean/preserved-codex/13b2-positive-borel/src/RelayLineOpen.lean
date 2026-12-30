import RelayLineSeparate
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

def lineModel (V : ZFCModel.{0}) (X b Y : V.obj) :=
  binaryInterval V X b ∧ ∀ x, V.mem x Y ↔ V.mem x X ∧ x ≠ V.empty ∧ x ≠ V.omega

theorem lineModel.exists (V : ZFCModel.{0}) : ∃ X b Y, lineModel V X b Y := by
  obtain ⟨X,b,h⟩ := binaryInterval.exists V
  obtain ⟨Y,d⟩ := V.cut X (push V.empty (V.env V.omega)) (fun s => s 0 ≠ s 1 ∧ s 0 ≠ s 2)
    (by int16410)
  exact ⟨X,b,Y,h,d⟩

theorem lineModel.sub (h : lineModel V X b Y) : V.sub Y X := fun _ a => ((h.2 _).mp a).1

theorem lineModel.fixed (h : lineModel V X b Y) (m : V.mem x Y) : V.app b x = x :=
  h.1.fixed (h.sub _ m)

def localOpen (V : ZFCModel.{0}) (P : V.obj → Prop) :=
  ∀ x, V.mem x (C V) → P x → ∃ k, V.mem k V.omega ∧
    ∀ y, V.mem y (C V) → MatchesWord V x y k → P y

def lineOpen (V : ZFCModel.{0}) (Y b A : V.obj) :=
  V.sub A Y ∧ localOpen V (fun x => V.mem (V.app b x) A)

def linePlaneOpen (V : ZFCModel.{0}) (H b A : V.obj) :=
  V.sub A H ∧ ∀ x y, V.mem x (C V) → V.mem y (C V) → V.atPair A (V.app b x) (V.app b y) →
    ∃ k, V.mem k V.omega ∧ ∀ u v, V.mem u (C V) → V.mem v (C V) →
      MatchesWord V x u k → MatchesWord V y v k → V.atPair A (V.app b u) (V.app b v)

theorem binaryInterval.small (h : binaryInterval V X b) (m : V.mem x X)
    (n : V.mem y (C V)) (t : V.app b y ≠ x) :
    ∃ k, V.mem k V.omega ∧ ∀ z, V.mem z (C V) → V.app b z = x → ¬MatchesWord V y z k := by
  obtain ⟨j,a,c⟩ := distinguish n (h.sub _ m)
  have v (w : MatchesWord V y x j) : False := t ((congrArg (V.app b) (c w)).trans (h.fixed m))
  by_cases p : ∃ z, V.mem z (C V) ∧ bitNext V V.omega z x
  · obtain ⟨z,q,r⟩ := p
    obtain ⟨i,d,e⟩ := distinguish n q
    obtain ⟨k,g,l,u⟩ := InternalTree.larger a d
    refine ⟨_,g,?_⟩
    intro w o s f
    have w₀ := h.rule _ o
    rw [s] at w₀
    rcases w₀ with rfl|w₁
    · exact v (InternalTree.shrink f l)
    have eq := (e (by rw [r.back w₁ q o]; exact InternalTree.shrink f u))
    exact t ((congrArg (V.app b) (eq.trans (r.back w₁ q o))).trans s)
  refine ⟨_,a,?_⟩
  intro z q s f
  have w₀ := h.rule _ q
  rw [s] at w₀
  exact v ((w₀.resolve_right (fun r => p ⟨_,q,r⟩)).symm ▸ f)

theorem binaryInterval.saturate (h : binaryInterval V X b) {P : V.obj → Prop} (e : localOpen V P) :
    localOpen V (fun x => ∀ z, V.mem z (C V) → V.app b z = V.app b x → P z) := by
  intro x a t
  obtain ⟨k,m,l⟩ := e _ a (t _ a rfl)
  obtain ⟨j,g⟩ := exceptionDepth.exists a m
  refine ⟨j,g.1,?_⟩
  intro y i w z n r
  by_cases q : x = y
  · exact t _ n (q.symm ▸ r)
  exact l _ n (g.close m i w q ((h.fiber i n).mp r.symm))

end IU13B2.Dyadic.InternalTree.Loom
