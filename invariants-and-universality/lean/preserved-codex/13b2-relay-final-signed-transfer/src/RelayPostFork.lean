import RelaySingleProjection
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


theorem Serviced.fork (h : Serviced V U J B R) (k : Cut V B i A)
    (m : V.mem i J ∨ i = J) (a : V.mem p A) (b : V.mem q A) :
    ∃ D, V.mem D U ∧ forkSet V A R p q D := by
  have t := h.earlyIn k m
  have sep (Z x) (w : V.mem Z U) (v : V.mem x A) :=
    from_sep (ciSide 1 2 0 3) h.sides h.transitive w
      (r₀ := push A (push R (V.env x)))
      (in_push _ (in_push _ (fun _ => h.transitive _ t _ v) h.order) t)
  obtain ⟨D,d,e⟩ := sep _ _ t a
  obtain ⟨H,w,y⟩ := sep _ _ d b
  refine ⟨H,w,fun x => (y _).trans ?_⟩
  rw [e,and_assoc]
  rfl

theorem Serviced.collect (h : Serviced V U J B R) (k : Cut V B i A)
    (m : V.mem i J ∨ i = J) (valid : ∀ p ∈ I, V.mem p A) (hits : Hits V A R U I)
    (pair : ∀ p ∈ I, ∀ q ∈ I, Bank13B2.common V A R p q) :
    SelectedRows V U A R I := by
  refine ⟨valid,?_,hits⟩
  intro p a q b
  obtain ⟨D,d,v⟩ := h.fork k m (valid _ a) (valid _ b)
  obtain ⟨x,u,_,n⟩ := hits _ d (fork_is_dense (cut_order h.law k) (valid _ a) v)
  have t := ((v _).mp n).2
  exact ⟨x,u,t.1.resolve_right (not_not.mpr (pair _ u _ a)),
    t.2.resolve_right (not_not.mpr (pair _ u _ b))⟩

end IU13B2.Dyadic.InternalTree.Loom
