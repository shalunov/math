import RelayLineDescend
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

def bandRelation (V : ZFCModel.{0}) (b U A B : V.obj) :=
  (∀ t, V.mem t B → ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ t = V.ordered x y) ∧
  ∀ x y, V.mem x (C V) → V.mem y (C V) → (V.atPair B x y ↔
    V.mem (V.app b x) U ∧ V.mem (V.app b y) U ∧ V.atPair A (V.app b x) (V.app b y))

theorem bandRelation.exists (h : lineModel V X b Y) (U A : V.obj) :
    ∃ B, bandRelation V b U A B := by
  obtain ⟨B,t⟩ := V.relate (C V) (C V) (push b (push U (V.env A)))
    (fun s => ∃ i j, V.atPair (s 2) (s 0) i ∧ V.atPair (s 2) (s 1) j ∧
      V.mem i (s 3) ∧ V.mem j (s 3) ∧ V.atPair (s 4) i j) (by int16410)
  change V.Rel (C V) (C V) B (fun x y => ∃ i j, V.atPair b x i ∧ V.atPair b y j ∧
    V.mem i U ∧ V.mem j U ∧ V.atPair A i j) at t
  refine ⟨B,t.1,?_⟩
  intro x y a c
  rw [t.2 _ _ a c]
  constructor
  · rintro ⟨_,_,e,k,w⟩
    rw [map_at h.1.map e,map_at h.1.map k]
    exact w
  exact fun w => ⟨_,_,(h.1.map.2 _ a).2,(h.1.map.2 _ c).2,w⟩

theorem bandRelation.sections (h : lineModel V X b Y) (o : lineOpen V Y b U)
    (d : bandClamp V Y b U g) (t : bandRelation V b U A B) (s : lineVertical V Y b A) :
    vertical V B := by
  intro x i
  change Event V (V.atPair B x)
  by_cases m : V.mem (V.app b x) U
  · have q := d.pull h (s _ (o.1 _ m))
    apply ((o.event h).both q).agree
    intro y j
    rw [t.2 _ _ i j,and_iff_right m]
    exact and_congr_right fun a => by rw [d.same _ j a]
  have e : COpen V V.empty := ⟨fun _ r => (V.laws.empty_spec _ r).elim,
    fun _ r => (V.laws.empty_spec _ r).elim⟩
  apply (open_event e).agree
  exact fun _ j => iff_of_false (V.laws.empty_spec _) (fun w => m ((t.2 _ _ i j).mp w).1)

theorem bandRelation.tests (h : lineModel V X b Y) (o : lineOpen V Y b U)
    (d : bandClamp V Y b U g) (t : bandRelation V b U A B) (s : lineTests V Y b A) :
    closedTests V B := by
  intro D f p m z
  obtain ⟨q,v,w⟩ := d.extend h p m z
  have e := d.pull h (s _ v)
  have e₁ := o.event h
  have e₂ := pull_event (continuous_borel m) e₁
  apply ((open_event p).neg.both (e₁.both (e₂.both e))).agree
  intro x a
  rw [t.2 _ _ a (m.1.2 _ a).1]
  apply and_congr_right
  intro u
  apply and_congr_right
  intro r
  apply and_congr_right
  intro j
  rw [d.same _ a r,w _ a u r j (o.1 _ r)]

theorem bandRelation.borel (c : closedBT V) (h : lineModel V X b Y) (o : lineOpen V Y b U)
    (d : bandClamp V Y b U g) (t : bandRelation V b U A B) (s : lineVertical V Y b A)
    (w : lineTests V Y b A) : planeBorel V B :=
  c _ t.1 (t.sections h o d s) (t.tests h o d w)

end IU13B2.Dyadic.InternalTree.Loom
