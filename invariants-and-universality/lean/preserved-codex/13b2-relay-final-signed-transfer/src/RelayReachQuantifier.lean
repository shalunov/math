import RelayReachClass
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

variable {W : (K : ZFCModel.{0}) → K.obj → K.obj → (Nat → K.obj) → K.obj → Prop}

theorem liftable.existsReal
    (u : liftable (fun K A d s => W K A d (fun i => s (i+1)) (s 0))) :
    liftable (fun K A d s => ∃ x, K.mem x (C K) ∧ W K A d s x) := by
  constructor
  · intro V
    unfold parameters
    apply Recordable.some
    apply Recordable.both (Recordable.real V 0)
    exact (u.definable V).withIndex (push 1 (push 2 (push 0 (fun i => i+3))))
  intro V F π A h g
  apply ((u.reflects V F π A h g).combine (h.reflect_chart (u.definable V) g A)).weaken
  intro i _ m y K e B d t s p
  have r (x : K.obj) (b : K.mem x (C K)) :
      W V A (e.j d) (e.j ∘ s) (e.j x) ↔ W K B d s x :=
    m.1 y K e B d t (push x s) (in_push s p b)
  constructor
  · rintro ⟨x,k,v⟩
    obtain ⟨b,z,rfl⟩ := t.base
    obtain ⟨a,w,f⟩ := gridBits.write z d
    have enter (l) (q : K.mem l (C K)) : V.mem (e.j l) (V.app F i) := by
      rw [t.reals]
      exact (e.mem _ _).mpr q
    obtain ⟨x',k',v'⟩ := m.2 y (e.j d) (e.j a) (grid_up t.chart e) (f.above e)
      (enter a w) (e.j ∘ s) (fun j => enter _ (p j)) ⟨x,k,v⟩
    rw [t.reals] at k'
    obtain ⟨q,a',rfl⟩ := (e.members _ _).mp k'
    exact ⟨_,a',(r _ a').mp v'⟩
  rintro ⟨x,k,v⟩
  exact ⟨_,old_real e k,(r _ k).mpr v⟩

theorem liftable.allReal
    (u : liftable (fun K A d s => W K A d (fun i => s (i+1)) (s 0))) :
    liftable (fun K A d s => ∀ x, K.mem x (C K) → W K A d s x) := by
  apply (liftable.existsReal (W := fun V A d s x => ¬ W V A d s x) u.neg).neg.congr
  intro V A d s
  simp only [not_exists,not_and,not_not]

end IU13B2.Dyadic.InternalTree.Loom
