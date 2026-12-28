import WeftNumberAcross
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

def evaluatorCode (V : ZFCModel.{0}) (π A L K i z : V.obj) :=
  V.mem z (C V) ∧ ∀ {E : ZFCModel.{0}} (e : Inclusion V E) (x y : E.obj),
    pairReal E (e.j π) (e.j z) x y ↔
      pairedTest E (e.j A) (e.j L) (e.j K) (e.j π) (e.j i) x y

theorem evaluator_code (d : Grid V π) (h : Circuit V A L R f) (m : V.mem i A) (K : V.obj) :
    ∃ z, evaluatorCode V π A L K i z := by
  obtain ⟨g,L',K',b⟩ := number_circuit h.1 m L K
  obtain ⟨j,a,rfl⟩ := b.2.1 _ m
  obtain ⟨z,l,c⟩ := recorded_rows d a b.2.2.1 b.2.2.2
  refine ⟨z,l,?_⟩
  intro E e x y
  have u := h.up e
  have t := numbered_up b e
  have v := deck_up d c e
  obtain ⟨_,q⟩ := numbered_rank u t
  have w (s) (i : E.mem s (C E)) := numbered_at u t v.2.2.1 i
  rw [←lift_app e b.1 a]
  constructor
  · rintro ⟨_,_,_,p,_,r,n,o⟩
    obtain ⟨rfl,rfl,rfl⟩ := same_deck v p.1
    exact ⟨_,r,n,(w _ r).mp o⟩
  rintro ⟨_,r,n,o⟩
  exact ⟨_,_,_,saved_iff.mpr ⟨v,_,_,q⟩,_,r,n,(w _ r).mpr o⟩

end IU13B2.Dyadic.InternalTree.Loom
