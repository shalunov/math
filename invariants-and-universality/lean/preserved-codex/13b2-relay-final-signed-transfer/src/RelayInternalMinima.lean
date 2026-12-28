import RelayInternalDiagram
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

def wellFoundedDiagram (V : ZFCModel.{0}) (π r : V.obj) :=
  ∀ x, V.mem x (C V) → x ≠ V.empty →
    ∃ i, V.mem i x ∧ ∀ j, V.mem j x → ¬ Bit V π r j i

theorem Diagram.wellFounded (b : Diagram V π Y d r) : wellFoundedDiagram V π r := by
  intro x m k
  have s := (V.laws.power_spec _ _).mp m
  obtain ⟨T,h⟩ := V.cut Y (push x (V.env d))
    (fun s => ∃ i, V.mem i (s 1) ∧ V.atPair (s 2) i (s 0)) (by int16410)
  change ∀ u, V.mem u T ↔ V.mem u Y ∧ ∃ i, V.mem i x ∧ V.atPair d i u at h
  have j (i) (n : V.mem i x) : V.mem (V.app d i) T :=
    (h _).mpr ⟨(b.list.2 _ (s _ n)).1,i,n,(b.list.2 _ (s _ n)).2⟩
  have a : T ≠ V.empty := by
    intro t
    apply k
    apply V.laws.ext
    intro i
    exact ⟨fun n => (V.laws.empty_spec _ (t ▸ j _ n)).elim,fun e => (V.laws.empty_spec _ e).elim⟩
  obtain ⟨z,w,l⟩ := V.laws.foundation _ a
  obtain ⟨_,i,u,p⟩ := (h z).mp w
  refine ⟨i,u,?_⟩
  intro v q e
  apply l _ _ (j v q)
  rw [←map_at b.list p]
  exact (b.bit _ _ (s _ q) (s _ u)).mp e

theorem wellFoundedDiagram.noPath (b : wellFoundedDiagram V π r)
    (m : V.Map g V.omega V.omega) :
    ¬ ∀ i, V.mem i V.omega → Bit V π r (V.app g (V.succ i)) (V.app g i) := by
  intro h
  obtain ⟨x,u⟩ := V.cut V.omega (push g (V.env V.omega))
    (fun s => ∃ i, V.mem i (s 2) ∧ V.atPair (s 1) i (s 0)) (by int16410)
  change ∀ y, V.mem y x ↔ V.mem y V.omega ∧ ∃ i, V.mem i V.omega ∧ V.atPair g i y at u
  have j (i) (n : V.mem i V.omega) : V.mem (V.app g i) x :=
    (u _).mpr ⟨(m.2 _ n).1,i,n,(m.2 _ n).2⟩
  obtain ⟨y,k,d⟩ := b x ((V.laws.power_spec _ _).mpr (fun _ n => ((u _).mp n).1))
    (fun e => V.laws.empty_spec _ (e ▸ j _ V.laws.infinity.1.1))
  obtain ⟨_,i,t,w⟩ := (u _).mp k
  exact d _ (j _ (V.laws.infinity.1.2 _ t)) (map_at m w ▸ h i t)

end IU13B2.Dyadic.InternalTree.Loom
