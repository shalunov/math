import RelayLinePull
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

theorem lineModel.descend (h : lineModel V X b Y) (m : V.Map f (C V) (C V))
    (t : localWords V f) (i : ∀ x, V.mem x (C V) → V.mem (V.app b (V.app f x)) Y)
    (j : ∀ x y, V.mem x (C V) → V.mem y (C V) → V.app b x = V.app b y →
      V.app b (V.app f x) = V.app b (V.app f y)) :
    ∃ g, lineContinuous V Y b g ∧ ∀ x, V.mem x (C V) → V.mem (V.app b x) Y →
      V.app g (V.app b x) = V.app b (V.app f x) := by
  obtain ⟨_,r⟩ := V.relate Y Y (push f (V.env b))
    (fun s => ∃ u, V.atPair (s 2) (s 0) u ∧ V.atPair (s 3) u (s 1)) (by int16410)
  change V.Rel Y Y _ (fun x y => ∃ u, V.atPair f x u ∧ V.atPair b u y) at r
  have sub (x) (p : V.mem x Y) : V.mem x (C V) := h.1.sub _ (h.sub _ p)
  obtain ⟨g,a,c⟩ := select r (fun _ p => ⟨_,i _ (sub _ p),_,(m.2 _ (sub _ p)).2,
    (h.1.map.2 _ (m.2 _ (sub _ p)).1).2⟩)
  have q (x) (p : V.mem x (C V)) (n : V.mem (V.app b x) Y) :
      V.app g (V.app b x) = V.app b (V.app f x) := by
    have e := j _ _ (sub _ n) p (h.fixed n)
    obtain ⟨_,d,k⟩ := c _ n
    rw [←e,map_at m d,map_at h.1.map k]
  refine ⟨g,⟨a,?_⟩,q⟩
  intro U o x p s
  obtain ⟨k,n,z⟩ := h.open_all.2.inter (t.pull m o.2) _ p
    ⟨s.1,by rw [← q _ p s.1]; exact s.2⟩
  refine ⟨_,n,?_⟩
  intro y d v
  obtain ⟨u,w⟩ := z _ d v
  exact ⟨u,by rw [q _ d u]; exact w⟩

theorem bandClamp.extend (h : lineModel V X b Y) (d : bandClamp V Y b U g)
    (o : COpen V B) (m : ContinuousBits V f)
    (zero : ∀ x, V.mem x (C V) → ¬V.mem x B → Eventual V V.omega x → V.app f x = V.empty) :
    ∃ q, lineContinuous V Y b q ∧ ∀ x, V.mem x (C V) → ¬ V.mem x B →
      V.mem (V.app b x) U → V.mem (V.app b (V.app f x)) U → V.mem (V.app b x) Y →
      V.app q (V.app b x) = V.app b (V.app f x) := by
  obtain ⟨F,a,c,e,w⟩ := interval_extension h.1 o m zero
  obtain ⟨p,s,r⟩ := joinMaps a d.map
  have l := c.join d.localBits a r
  have v (x) (u : V.mem x (C V)) : V.mem (V.app b (V.app p x)) Y := by
    rw [r _ u]
    exact d.into _ (a.2 _ u).1
  obtain ⟨q,z,y⟩ := h.descend s l v (by
    intro x y i j t
    rw [r _ i,r _ j]
    exact d.desc _ _ (a.2 _ i).1 (a.2 _ j).1 (w _ _ i j t))
  refine ⟨q,z,?_⟩
  intro x u t _ k n
  rw [y _ u n,r _ u,e _ u t,d.same _ (m.1.2 _ u).1 k]

end IU13B2.Dyadic.InternalTree.Loom
