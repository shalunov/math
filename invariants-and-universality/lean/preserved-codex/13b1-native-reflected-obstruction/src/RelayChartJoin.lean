import RelayChartCollapse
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

theorem union_event {P Q : V.obj → Prop} (p : Event V P) (q : Event V Q) :
    Event V (fun t => P t ∨ Q t) :=
  (p.neg.imp q).agree (fun _ _ => by tauto)

theorem eq_event {P Q : V.obj → Prop} (p : Event V P) (q : Event V Q) :
    Event V (fun t => P t ↔ Q t) :=
  ((p.imp q).both (q.imp p)).agree (fun _ _ => by tauto)

theorem row_event (b : BorelMap V f) (i n π : V.obj) :
    Event V (fun t => ∃ j, V.mem j (V.app f t) ∧ Address V π i j n) := by
  obtain ⟨_,r⟩ := V.relate V.omega (C V) (push π (push i (push n (V.env f))))
    (fun s => Address V (s 2) (s 3) (s 0) (s 4) ∧
      ∃ u, V.atPair (s 5) (s 1) u ∧ V.mem (s 0) u) (by unfold Address; int16410)
  change V.Rel V.omega (C V) _ (fun j t => Address V π i j n ∧
    ∃ u, V.atPair f t u ∧ V.mem j u) at r
  apply (event_some r ?_).agree
  · intro t m
    constructor
    · rintro ⟨j,_,a,_,e,k⟩
      exact ⟨_,by rwa [map_at b.1 e],a⟩
    rintro ⟨j,k,a⟩
    exact ⟨_,(V.laws.power_spec _ _).mp (b.1.2 _ m).1 _ k,a,_,(b.1.2 _ m).2,k⟩
  intro j _
  apply ((constant_event V (Address V π i j n)).both (pull_event b (bit_event V j))).agree
  intro t m
  exact and_congr_right (fun _ => ⟨fun k => ⟨_,(b.1.2 _ m).2,k⟩,
    fun ⟨_,e,k⟩ => by rwa [map_at b.1 e]⟩)

theorem join_event (d₁ : Grid V π) (p : BorelMap V f) (q : BorelMap V g) :
    ∃ h, BorelMap V h ∧ ∀ t, V.mem t (C V) →
      JoinBits V π (V.app f t) (V.app g t) (V.app h t) := by
  obtain ⟨_,r⟩ := V.relate (C V) (C V) (push π (push f (push g (push V.empty (V.env V.one)))))
    (fun s => ∃ x y, V.atPair (s 3) (s 0) x ∧ V.atPair (s 4) (s 0) y ∧
      ∀ n, V.mem n (s 1) ↔ (∃ i, V.mem i x ∧ Address V (s 2) (s 5) i n) ∨
        ∃ i, V.mem i y ∧ Address V (s 2) (s 6) i n) (by unfold Address; int16410)
  change V.Rel (C V) (C V) _ (fun t u => ∃ x y, V.atPair f t x ∧ V.atPair g t y ∧
    JoinBits V π x y u) at r
  obtain ⟨h,m,w⟩ := select r (fun t b => by
    obtain ⟨_,k,e⟩ := join_bits d₁ (V.app f t) (V.app g t)
    exact ⟨_,k,_,_,(p.1.2 _ b).2,(q.1.2 _ b).2,e⟩)
  have j (t) (b : V.mem t (C V)) : JoinBits V π (V.app f t) (V.app g t) (V.app h t) := by
    obtain ⟨_,_,u,v,l⟩ := w _ b
    rwa [map_at p.1 u,map_at q.1 v]
  exact ⟨h,borel_map ⟨m,fun n _ =>
    (union_event (row_event p V.empty n π) (row_event q V.one n π)).agree
      (fun t b => (j _ b n).symm)⟩,j⟩

end IU13B2.Dyadic.InternalTree.Loom
