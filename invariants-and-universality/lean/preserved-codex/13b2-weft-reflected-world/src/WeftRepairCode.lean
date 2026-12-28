import WeftCorrection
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

def pairReal (V : ZFCModel.{0}) (π z x y : V.obj) :=
  ∃ L K i, savedGraph V V.omega π z V.empty V.one V.two L K i ∧
    pairedTest V V.omega L K π i x y

theorem same_deck (d : deck V V.omega π z V.empty V.one V.two L K i)
    (h : deck V V.omega π z V.empty V.one V.two L' K' j) :
    L = L' ∧ K = K' ∧ i = j :=
  ⟨rel_ext d.1 h.1,rel_ext d.2.1 h.2.1,
    (h.2.2.2 _ d.2.2.1).mp ((d.2.2.2 _ d.2.2.1).mpr rfl)⟩

theorem repair_code (d : Grid V π) (v : vertical V A) (c : Count V B) :
    ∃ z, V.mem z (C V) ∧ ∀ x y, V.mem x (C V) → V.mem y (C V) →
      (pairReal V π z x y ↔ V.mem x B ∧ V.atPair A x y) := by
  obtain ⟨Z,w⟩ := correct_columns d v c
  obtain ⟨z,L,K,i,t,h,u⟩ := code_borel d w.1
  refine ⟨z,t,?_⟩
  intro x y m n
  apply Iff.trans _ (repaired_iff d w m n)
  constructor
  · rintro ⟨_,_,_,l,_,b,j,q⟩
    obtain ⟨rfl,rfl,rfl⟩ := same_deck h.1 l.1
    exact ⟨_,b,j,(u _ b).mpr q⟩
  rintro ⟨_,b,j,q⟩
  exact ⟨_,_,_,h,_,b,j,(u _ b).mp q⟩

theorem code_exception (d : Grid V π) (c : Count V B) :
    ∃ z, V.mem z (C V) ∧ ∀ x y, V.mem x (C V) → V.mem y (C V) →
      (pairReal V π z x y ↔ V.mem x B) := by
  obtain ⟨D,p⟩ := V.cartesian (C V) (C V)
  have h (x y) (m : V.mem x (C V)) (n : V.mem y (C V)) :=
    (product_entry p x y).mpr ⟨m,n⟩
  have v : vertical V D := by
    intro x m
    obtain ⟨U,u,w⟩ := constant_event V True
    exact ⟨U,u,fun _ n => (w _ n).trans (iff_true_intro (h _ _ m n)).symm⟩
  obtain ⟨z,r,t⟩ := repair_code d v c
  exact ⟨z,r,fun _ _ m n => (t _ _ m n).trans (and_iff_left (h _ _ m n))⟩

end IU13B2.Dyadic.InternalTree.Loom
