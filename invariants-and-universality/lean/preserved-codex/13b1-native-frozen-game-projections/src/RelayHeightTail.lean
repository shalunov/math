import RelayHeightChain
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

structure nestedRows (V : ZFCModel.{0}) (A g : V.obj) : Prop where
  maps : V.Map g V.omega (V.power A)
  inhabited : ∀ n, V.mem n V.omega → ∃ x, V.mem x (V.app g n)
  step : ∀ n, V.mem n V.omega → V.sub (V.app g (V.succ n)) (V.app g n)

def onTail (V : ZFCModel.{0}) (g : V.obj) (p : V.obj → Prop) :=
  ∃ n, V.mem n V.omega ∧ ∀ x, V.mem x (V.app g n) → p x

theorem nestedRows.shrink (h : nestedRows V A g) (m : V.mem n V.omega) (l : V.mem i n) :
    V.sub (V.app g n) (V.app g i) := by
  let p (n) := ∀ i a b, V.mem i n → V.atPair g i a → V.atPair g n b → V.sub b a
  have d : ∀ n, V.mem n V.omega → p n := by
    refine V.induct (V.env g) (fun s => ∀ i a b, V.mem i (s 0) → V.atPair (s 1) i a →
      V.atPair (s 1) (s 0) b → V.sub b a) (by int16410) ?_ ?_
    · exact fun i _ _ t => (V.laws.empty_spec i t).elim
    intro n u q
    change p n at q
    change p (V.succ n)
    intro i a b j v w
    rw [←map_at h.maps w]
    rcases (V.mem_succ _ _).mp j with k|rfl
    · exact fun _ e => q _ _ _ k v (h.maps.2 _ u).2 _ (h.step _ u _ e)
    rw [←map_at h.maps v]
    exact h.step _ u
  exact d n m _ _ _ l (h.maps.2 _ (V.omega_ord.1 _ m _ l)).2 (h.maps.2 _ m).2

theorem nestedRows.meet (h : nestedRows V A g) {P Q : V.obj → Prop}
    (p : onTail V g P) (q : onTail V g Q) : ∃ x, P x ∧ Q x := by
  obtain ⟨i,a,b⟩ := p
  obtain ⟨j,c,d⟩ := q
  rcases V.omega_ord.2.2 _ _ a c with rfl|e|e
  · obtain ⟨x,m⟩ := h.inhabited _ c
    exact ⟨x,b _ m,d _ m⟩
  · obtain ⟨x,m⟩ := h.inhabited _ c
    exact ⟨x,b _ (h.shrink c e _ m),d _ m⟩
  obtain ⟨x,m⟩ := h.inhabited _ a
  exact ⟨x,b _ m,d _ (h.shrink a e _ m)⟩

theorem nestedRows.all (h : nestedRows V A g) {P : V.obj → Prop}
    (p : ∀ x, V.mem x A → P x) : onTail V g P :=
  ⟨_,V.laws.infinity.1.1,fun _ m => p _ ((V.laws.power_spec _ _).mp
    (h.maps.2 _ V.laws.infinity.1.1).1 _ m)⟩

theorem nestedRows.limit (h : nestedRows V A g) :
    ∃ t, V.mem t (C V) ∧ ∀ n, V.mem n V.omega → (V.mem n t ↔ onTail V g (fun x => V.mem n x)) := by
  obtain ⟨t,d⟩ := V.cut V.omega (push V.omega (V.env g))
    (fun s => ∃ i a, V.mem i (s 1) ∧ V.atPair (s 2) i a ∧ ∀ x, V.mem x a → V.mem (s 0) x)
    (by int16410)
  refine ⟨_,(V.laws.power_spec _ _).mpr (fun _ m => ((d _).mp m).1),?_⟩
  intro n m
  refine (d n).trans ⟨?_,?_⟩
  · rintro ⟨_,i,_,p,q,r⟩
    exact ⟨i,p,by rwa [map_at h.maps q]⟩
  rintro ⟨i,p,q⟩
  exact ⟨m,i,_,p,(h.maps.2 _ p).2,q⟩

end IU13B2.Dyadic.InternalTree.Loom
