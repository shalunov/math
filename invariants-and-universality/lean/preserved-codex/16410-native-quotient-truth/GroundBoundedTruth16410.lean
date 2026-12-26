import GroundCheckCoherence16410

/-! Bounded first-order truth for the same ground embedding and actual
Cohen quotient. The bounded formulas are coded in the existing language;
the theorem neither assumes nor concludes full elementarity or quotient ZFC. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU16410.CohenRealization
open IU11121.Forcing

inductive BoundedFormula where
  | equal (i j : Nat)
  | member (i j : Nat)
  | bot
  | imp (a b : BoundedFormula)
  | allIn (i : Nat) (a : BoundedFormula)

def BoundedFormula.formula : BoundedFormula → Formula
  | .equal i j => .eq i j
  | .member i j => .mem i j
  | .bot => .bot
  | .imp a b => .imp a.formula b.formula
  | .allIn i a => .all (.imp (.mem 0 (i+1)) a.formula)

private theorem push_comp {X Y : Type} (e : X → Y) (a : X) (s : Nat → X) :
    e ∘ push a s = push (e a) (e ∘ s) := by
  funext i
  cases i <;> rfl

/-- The same raw formula is true on actual ground objects exactly when
true on their ordinary check names in the specified generic quotient. -/
theorem bounded_truth {V : ZFCModel.{0}} (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) (p : BoundedFormula) (s : Nat → V.obj) :
    p.formula.holds g.mem (groundQuotientMap cover g ∘ s) ↔ p.formula.holds V.mem s := by
  let e := groundQuotientMap cover g
  induction p generalizing s with
  | equal i j =>
    change e (s i) = e (s j) ↔ s i = s j
    exact ⟨fun h => groundQuotientMap_injective cover g h,fun h => congrArg e h⟩
  | member i j =>
    exact groundQuotientMap_mem_iff cover g _ _
  | bot => exact Iff.rfl
  | imp a b ih jh => exact imp_congr (ih s) (jh s)
  | allIn i a ih =>
    change (∀ q, g.mem q (e (s i)) → a.formula.holds g.mem (push q (e ∘ s))) ↔
      (∀ x, V.mem x (s i) → a.formula.holds V.mem (push x s))
    constructor
    · intro H x hx
      have h := H (e x) ((groundQuotientMap_mem_iff cover g _ _).mpr hx)
      apply (ih (push x s)).mp
      exact (push_comp e x s).symm ▸ h
    · intro H q hq
      obtain ⟨x,hx,rfl⟩ := (groundQuotientMap_members cover g _ _).mp hq
      have h := (ih (push x s)).mpr (H x hx)
      exact (push_comp e x s) ▸ h

end IU16410.CohenRealization

#print axioms IU16410.CohenRealization.bounded_truth
