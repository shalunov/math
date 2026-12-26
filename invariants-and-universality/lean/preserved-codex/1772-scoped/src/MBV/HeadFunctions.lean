import MBV.Bank

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround

def Functional {P X Y : Type u} [Preorder P] (f : X → Y → PosetRO P) : Prop :=
  (∀ x, (⨆ y, f x y) = ⊤) ∧ ∀ x y z, y ≠ z → Disjoint (f x y) (f x z)

theorem count_functions {P X Y : Type u} [Preorder P] {b : Cardinal.{u}}
    (hb : ℵ₀ ≤ b)
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (hX : #X ≤ b) (hP : #P ≤ b) (hY : #Y = succ b) :
    #{f : X → Y → PosetRO P // Functional f} ≤ succ b := by
  classical
  let A := {f : X → Y → PosetRO P // Functional f}
  -- Record exactly the labels already decided at each condition.
  let code (f : A) (t : X × P) : Option Y :=
    if h : ∃ y, t.2 ∈ roSet (f.val t.1 y) then some h.choose else none
  have read (f : A) (x : X) (p : P) (y : Y) :
      code f (x,p) = some y ↔ p ∈ roSet (f.val x y) := by
    unfold code
    split
    · next h =>
      constructor
      · intro e
        exact (Option.some.inj e) ▸ h.choose_spec
      · intro hy
        apply congrArg some
        by_contra ne
        have hd := disjoint_iff_inf_le.1 (f.property.2 x h.choose y ne)
        exact roSet_bot p (hd ((roSet_inf _ _ p).2 ⟨h.choose_spec,hy⟩))
    · next h => exact iff_of_false (by simp) (fun hy => h ⟨y,hy⟩)
  have inj : Function.Injective code := by
    intro f g e
    apply Subtype.ext
    funext x y
    have h (p : P) : p ∈ roSet (f.val x y) ↔ p ∈ roSet (g.val x y) := by
      rw [← read,← read,e]
    exact le_antisymm (fun p => (h p).1) (fun p => (h p).2)
  have hDom : #(X × P) ≤ b := by
    simp only [mk_prod,Cardinal.lift_id]
    exact (mul_le_mul' hX hP).trans_eq ((mul_eq_max hb hb).trans (max_self _))
  apply (mk_le_of_injective inj).trans
  rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id,mk_option,hY,
    Cardinal.add_one_eq (hb.trans (le_succ _))]
  exact (power_le_power_left (succ_ne_zero _) hDom).trans_eq
    (SparseSpectrum.successor_power_of_gch hb (gch b hb) le_rfl (aleph0_pos.trans_le hb).ne')

#print axioms count_functions
end MixedBV
end
