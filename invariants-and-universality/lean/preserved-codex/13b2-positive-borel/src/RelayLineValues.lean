import RelayLineFinite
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

theorem joinMaps (m : V.Map f A B) (n : V.Map g B X) :
    ∃ h, V.Map h A X ∧ ∀ x, V.mem x A → V.app h x = V.app g (V.app f x) := by
  obtain ⟨_,w⟩ := V.relate A X (push f (V.env g))
    (fun s => ∃ a, V.atPair (s 2) (s 0) a ∧ V.atPair (s 3) a (s 1)) (by int16410)
  change V.Rel A X _ (fun t y => ∃ a, V.atPair f t a ∧ V.atPair g a y) at w
  obtain ⟨h,l,d⟩ := select w (fun _ i => by
    have k := m.2 _ i
    have j := n.2 _ k.1
    exact ⟨_,j.1,_,k.2,j.2⟩)
  refine ⟨_,l,?_⟩
  intro x i
  obtain ⟨_,p,q⟩ := d _ i
  rw [map_at m p,map_at n q]

structure boundaryValues (V : ZFCModel.{0}) (A f p : V.obj) : Prop where
  map : V.Map p (C V) (C V)
  choice : ∀ x, V.mem x (C V) → ∃ z, V.mem z (C V) ∧ twinBit V V.omega x z ∧
    V.app p x = V.app f z
  common : ∀ x y, V.mem x (C V) → V.mem y (C V) → bitNext V V.omega x y →
    V.app p x = V.app p y
  keep : ∀ x, V.mem x (C V) → ¬V.mem x A → V.app p x = V.app f x

theorem boundaryValues.exists (h : binaryInterval V X b) (m : V.Map f (C V) (C V))
    (zero : ∀ x, V.mem x (C V) → ¬V.mem x A → Eventual V V.omega x → V.app f x = V.empty) :
    ∃ p, boundaryValues V A f p := by
  obtain ⟨_,w⟩ := V.relate X (C V) (push b (push A (V.env (C V))))
    (fun s => V.atPair (s 2) (s 1) (s 0) ∧
      ((∃ z, V.mem z (s 4) ∧ V.atPair (s 2) z (s 0) ∧ ¬ V.mem z (s 3)) → ¬ V.mem (s 1) (s 3)))
    (by int16410)
  change V.Rel X (C V) _ (fun u x => V.atPair b x u ∧
    ((∃ z, V.mem z (C V) ∧ V.atPair b z u ∧ ¬ V.mem z A) → ¬ V.mem x A)) at w
  obtain ⟨r,d,e⟩ := select w (by
    intro u i
    by_cases z : ∃ z, V.mem z (C V) ∧ V.atPair b z u ∧ ¬ V.mem z A
    · obtain ⟨x,n,t,s⟩ := z
      exact ⟨x,n,t,fun _ => s⟩
    exact ⟨u,h.sub _ i,by simpa only [h.fixed i] using (h.map.2 _ (h.sub _ i)).2,
      fun t => (z t).elim⟩)
  obtain ⟨s,k,c⟩ := joinMaps h.map d
  obtain ⟨p,t,g⟩ := joinMaps k m
  have a (x) (i : V.mem x (C V)) : twinBit V V.omega x (V.app s x) := by
    apply (h.fiber i (k.2 _ i).1).mp
    rw [c _ i]
    exact (map_at h.map (e _ (h.map.2 _ i).1).1).symm
  refine ⟨p,t,fun _ i => ⟨_,(k.2 _ i).1,a _ i,g _ i⟩,?_,?_⟩
  · intro x y i j n
    rw [g _ i,g _ j,c _ i,c _ j,(h.fiber i j).mpr (.inr (.inl n))]
  intro x i j
  have l : ¬ V.mem (V.app s x) A := by
    rw [c _ i]
    exact (e _ (h.map.2 _ i).1).2 ⟨x,i,(h.map.2 _ i).2,j⟩
  rw [g _ i]
  rcases a _ i with t|t|t
  · exact congrArg (V.app f) t.symm
  · rw [zero _ (k.2 _ i).1 l t.eventual.2,zero _ i j t.eventual.1]
  rw [zero _ (k.2 _ i).1 l t.eventual.1,zero _ i j t.eventual.2]

end IU13B2.Dyadic.InternalTree.Loom
