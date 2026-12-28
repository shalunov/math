import IU4102FrozenSections
import IU4102SplitReplace
import IU4102JointOrbitSlice
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o N X p u v e k i j l c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁
  h U₀ U D₀ D₂ P Q D A B Z n b d x s t y g M F V₂ V₃ c₂ p₁ p₃ q₃ q₁ z₀ : V}
variable {priv₀ local₀ local₂ : Prop}
variable {h' f A' B' Y Z' : V}

/-- The split row is provided separately by the common label tape.
Only the other active coordinates are read from the two chart outputs. -/
def Protected (w k i l c D₀ D₂ A B : V) : Prop :=
  (∀ r, r ∈ l → r ≠ k → ∀ g, val D₀ r g ↔ val A r g) ∧ RawBelow D₂ B k ∧
    ∀ m t, m ∈ w → Incident c t → (LinkBit D₂ i m t ↔ LinkBit B i m t)

theorem Protected.transfer (H : ZF V) (ki : succ k i)
    (ok : Protected w k i l c₀ D₀ D₂ A B) (left : OffSplit k A A') (right : OffSplit k B B') :
    Protected w k i l c₀ D₀ D₂ A' B' := by
  have ne : i ≠ k := by intro e'; subst i; exact noSelfMem H k (succMem ki)
  exact ⟨fun r rl rk g => (ok.1 _ rl rk g).trans (left _ rk g),
    fun r rk g => (ok.2.1 _ rk g).trans (right _ (by intro eq; subst r; exact noSelfMem H k rk) g),
    fun m t mw tc => (ok.2.2 _ _ mw tc).trans (SameSplit.links (right _ ne) m t)⟩

def FrozenMotion (w I z o X k i l c h' f x V₀ V₁ D D₀ D₂ : V) : Prop :=
  ∀ π, LocalPermutation w π → ∃ y r A B, DigitMotion w I z o π r ∧
    ReadCoordinates w r x y ∧ A ∈ X ∧ B ∈ X ∧
    LabelRead w I z o k h' A y ∧ LabelRead w I z o k f B y ∧
    Protected w k i l c D₀ D₂ A B ∧ FrozenSection w i c l V₀ V₁ D A B

theorem LockedRows.extend (ki : succ k i) (ij : succ i j)
    (old : LockedRows k i c₀ D₂ Y) (below : RawBelow Y Z j) : LockedRows k i c₀ D₂ Z := by
  have kj := (ij k).mpr (.inl (succMem ki))
  exact ⟨fun r rk g => (old.1 _ rk g).trans
      (below _ ((ij _).mpr (.inl ((ki _).mpr (.inl rk)))) g),
    fun t x inc => (old.2.1 _ _ inc).trans (relReplace (below _ kj) t x),
    fun m t inc => (old.2.2 _ _ inc).trans (SameSplit.links (below _ (succMem ij)) m t)⟩

theorem LockedRows.restore
    (rd : RawAddressData w a D₂) (rz : RawAddressData w a Z)
    (ki : succ k i) (same : LockedRows k i c₀ D₂ Y)
    (fr : Frozen w i c₀ l A Y B Z) : LockedRows k i c₀ D₂ Z := by
  refine ⟨fun r rk g => (same.1 _ rk g).trans (fr.2.1 _ ((ki _).mpr (.inl rk)) g),
    fun t x tc => (same.2.1 _ _ tc).trans (relReplace (fr.2.1 _ (succMem ki)) t x),?_⟩
  intro m t inc
  by_cases mw : m ∈ w
  · exact (same.2.2 _ _ inc).trans (fr.2.2 _ _ mw inc)
  have no {D : V} (r : RawAddressData w a D) : ¬ LinkBit D i m t := by
    rintro ⟨_,⟨_,df,fx⟩,_⟩
    exact mw (typed (r.roster df) fx).1
  exact iff_of_false (no rd) (no rz)

#print axioms Protected.transfer
#print axioms LockedRows.extend
#print axioms LockedRows.restore
end IU4102.Native
