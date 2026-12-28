import WeftGraphDown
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

def reflectedList (e : Inclusion V E) (π A f : V.obj) (B h : E.obj) :=
  sectionList V π A f ∧ sectionList E (e.j π) B h ∧
  (∀ x, V.mem x (C V) → e.j (V.app f x) = E.app h (e.j x)) ∧
    ∀ x, V.mem x (C V) → ∃ L K i, savedGraph V V.omega π (V.app f x) V.empty V.one V.two L K i ∧
      (∀ y, V.mem y (C V) → (V.atPair A x y ↔ Lit V V.omega L K y i)) ∧
      ∀ y, E.mem y (C E) → (E.atPair B (e.j x) y ↔ Lit E E.omega (e.j L) (e.j K) y (e.j i))

theorem list_down (e : Inclusion V E) (d : Grid V π) {B h : E.obj}
    (t : sectionList E (e.j π) B h)
    (r : V.Rel (C V) (C V) A (fun x y => E.atPair B (e.j x) (e.j y)))
    (m : V.Map f (C V) (C V)) (c : ∀ x, V.mem x (C V) → e.j (V.app f x) = E.app h (e.j x)) :
    reflectedList e π A f B h := by
  suffices z : ∀ x, V.mem x (C V) → ∃ L K i, savedGraph V V.omega π (V.app f x) V.empty V.one V.two L K i ∧
      (∀ y, V.mem y (C V) → (V.atPair A x y ↔ Lit V V.omega L K y i)) ∧
      ∀ y, E.mem y (C E) → (E.atPair B (e.j x) y ↔ Lit E E.omega (e.j L) (e.j K) y (e.j i)) by
    refine ⟨⟨m,?_⟩,t,c,z⟩
    intro x u
    obtain ⟨L,K,i,a,b,_⟩ := z _ u
    exact ⟨L,K,i,a,b⟩
  intro x u
  obtain ⟨_,_,_,a,b⟩ := t.2 _ (old_real e u)
  rw [← c _ u] at a
  obtain ⟨L,K,i,rfl,rfl,rfl,l⟩ := graph_down e d a
  obtain ⟨v,_,_,w⟩ := saved_iff.mp l
  refine ⟨L,K,i,l,?_,b⟩
  intro y p
  have z := b _ (old_real e p)
  rw [←e.natural] at z
  exact (r.2 _ _ u p).trans (z.trans (lit_absolute w e v.2.2.1 K y))

end IU13B2.Dyadic.InternalTree.Loom
