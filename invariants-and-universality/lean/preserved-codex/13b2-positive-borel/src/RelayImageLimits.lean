import RelayImageRun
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

theorem nestedRows.respects (a : nestedRows V U y) (p : V.sub U (C V))
    (l : Loom.locks V t y) (b : V.mem t (C V)) (m : ContinuousBits V f)
    (q : ∀ x z, V.mem x (C V) → V.mem z (C V) → MatchesWord V x z k →
      (V.mem n (V.app f x) ↔ V.mem n (V.app f z))) (c : V.mem k V.omega)
    (h : V.mem x (V.app y k)) (e : V.atPair f x z) :
    V.mem n (V.app f t) ↔ V.mem n z := by
  have s := p _ ((V.laws.power_spec _ _).mp (a.maps.2 _ c).1 _ h)
  rw [← map_at m.1 e]
  exact q _ _ b s (a.matches l c h)

theorem locked_image (s : SigmaC V S) (m : ContinuousBits V f)
    (a : nestedRows V U y) (b : nestedRows V X z) (p : V.sub U (C V)) (q : V.sub X (C V))
    (c : V.mem t (C V)) (d : V.mem u (C V)) (l : Loom.locks V t y) (r : Loom.locks V u z)
    (w : ∀ n, V.mem n V.omega → noSplit V S f (V.app y n) (V.app z n)) :
    V.app f t = V.app f u := by
  apply V.laws.ext
  intro n
  by_cases i : V.mem n V.omega
  · obtain ⟨k,k₀,h⟩ := m.2 _ i
    obtain ⟨B,v,j⟩ := bit_event V n
    have e := w k k₀
    have at₀ {x z} (o : V.atPair f x z) : V.mem z (C V) := (pair_domain m.1 o).2
    constructor
    · intro h₀
      by_contra h₁
      exact e ⟨_,v.2 _ s,fun _ _ x₀ z₀ => (j _ (at₀ z₀)).mpr ((a.respects p l c m h k₀ x₀ z₀).mp h₀),
        fun _ _ x₀ z₀ v₀ => h₁ ((b.respects q r d m h k₀ x₀ z₀).mpr ((j _ (at₀ z₀)).mp v₀))⟩
    intro h₁
    by_contra h₀
    exact (e.swap s m.1 (fun _ o => p _ ((V.laws.power_spec _ _).mp (a.maps.2 _ k₀).1 _ o)))
      ⟨_,v.2 _ s,fun _ _ x₀ z₀ => (j _ (at₀ z₀)).mpr ((b.respects q r d m h k₀ x₀ z₀).mp h₁),
        fun _ _ x₀ z₀ v₀ => h₀ ((a.respects p l c m h k₀ x₀ z₀).mpr ((j _ (at₀ z₀)).mp v₀))⟩
  exact iff_of_false (fun u => i ((V.laws.power_spec _ _).mp (m.1.2 _ c).1 _ u))
    (fun u => i ((V.laws.power_spec _ _).mp (m.1.2 _ d).1 _ u))

theorem nestedRows.tail_bits (a : nestedRows V A g) (h : Loom.locks V t g) (n) (m : V.mem n V.omega) :
    V.mem n t ↔ onTail V g (fun x => V.mem n x) := by
  have u := V.laws.infinity.1.2 _ m
  constructor
  · exact fun b => ⟨_,u,fun _ i => (h _ m _ i).mp b⟩
  intro q
  have p : onTail V g (fun y => V.mem y (V.app g (V.succ n))) := ⟨_,u,fun _ p => p⟩
  obtain ⟨_,r,s⟩ := a.meet q p
  exact (h _ m _ s).mpr r

theorem image_separation (s : SigmaC V S) (m : ContinuousBits V f) (a : BorelC V U)
    (b : BorelC V X) (p : ∀ x y, V.mem x U → V.mem y X → V.app f x ≠ V.app f y) :
    ∃ B, V.mem B S ∧ (∀ x, V.mem x U → V.mem (V.app f x) B) ∧
      ∀ y, V.mem y X → ¬V.mem (V.app f y) B := by
  by_cases h : noSplit V S f U X
  · obtain ⟨π,d⟩ := grid_exists V
    obtain ⟨_,L,K,i,_,o,w⟩ := code_borel d a
    obtain ⟨_,P,Q,j,_,o',w'⟩ := code_borel d b
    obtain ⟨k,_,_,c⟩ := saved_iff.mp o
    obtain ⟨k',_,_,c'⟩ := saved_iff.mp o'
    obtain ⟨y,z,y₀,z₀,e⟩ := h.run s m.1 a.1 b.1 c c' K Q
    obtain ⟨t,g,r⟩ := y₀.locks fun _ n => (e _ n).2.1.2.2
    obtain ⟨u,g',r'⟩ := z₀.locks fun _ n => (e _ n).2.2.2.2
    have q := y₀.read c (fun _ n => (e _ n).2.1.2.1) g (y₀.tail_bits r) k.2.2.1
      (fun _ y => (w _ (a.1 _ y)).mp y)
    have q' := z₀.read c' (fun _ n => (e _ n).2.2.2.1) g' (z₀.tail_bits r') k'.2.2.1
      (fun _ y => (w' _ (b.1 _ y)).mp y)
    exact (p _ _ ((w _ g).mpr q) ((w' _ g').mpr q')
      (locked_image s m y₀ z₀ a.1 b.1 g g' r r' (fun _ n => (e _ n).1))).elim
  obtain ⟨_,v,e,j⟩ := not_not.mp h
  exact ⟨_,v,fun _ i => e _ _ i (m.1.2 _ (a.1 _ i)).2,fun _ i => j _ _ i (m.1.2 _ (b.1 _ i)).2⟩

end IU13B2.Dyadic.InternalTree.Loom
