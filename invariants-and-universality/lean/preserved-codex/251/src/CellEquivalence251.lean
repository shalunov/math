import EventualEquality

/-! Change the bit presentation and the column names of the original source.
The row and bit positions never move. -/
open Function Set

namespace LS.IdealPrime.Transport251

abbrev CellBase (J : Type) := (J × ℕ) → ℕ → Bool

variable {J L : Type}

def sameP (x y : CellBase L) : Prop :=
  ∀ j, {m | x (j,m) ≠ y (j,m)}.Finite

def bit : ZMod 2 ≃ₜ Bool :=
  ⟨finTwoEquiv, continuous_of_discreteTopology, continuous_of_discreteTopology⟩

def tape : (ℕ → ZMod 2) ≃ₜ (ℕ → Bool) :=
  Homeomorph.piCongrRight (fun _ => bit)

def code (e : J ≃ L) : X J ≃ₜ CellBase L where
  toFun x c := tape (x (e.symm c.1,c.2))
  invFun y c := tape.symm (y (e c.1,c.2))
  left_inv x := by
    funext c
    simp
  right_inv y := by
    funext c
    simp
  continuous_toFun := continuous_pi fun c =>
    tape.continuous.comp (continuous_apply (e.symm c.1,c.2))
  continuous_invFun := continuous_pi fun c =>
    tape.symm.continuous.comp (continuous_apply (e c.1,c.2))

theorem code_cell (e : J ≃ L) (x y : X J) (c : L × ℕ) :
    code e x c = code e y c ↔ x (e.symm c.1,c.2) = y (e.symm c.1,c.2) :=
  tape.injective.eq_iff

theorem decode_cell (e : J ≃ L) (x y : CellBase L) (c : J × ℕ) :
    (code e).symm x c = (code e).symm y c ↔ x (e c.1,c.2) = y (e c.1,c.2) :=
  tape.symm.injective.eq_iff

theorem code_sameP (e : J ≃ L) (x y : X J) : sameP (code e x) (code e y) ↔ P x y := by
  rw [P_iff]
  unfold sameP
  simp only [ne_eq, code_cell]
  constructor
  · intro h j
    simpa only [Equiv.symm_apply_apply] using h (e j)
  · exact fun h l => h (e.symm l)

theorem decode_P (e : J ≃ L) (x y : CellBase L) :
    P ((code e).symm x) ((code e).symm y) ↔ sameP x y := by
  rw [← code_sameP e, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

theorem measurable_code [Countable J] [Countable L] (e : J ≃ L) :
    Measurable (code e) ∧ Measurable (code e).symm :=
  ⟨(code e).measurable, (code e).symm.measurable⟩

theorem conjugate (e : J ≃ L) (r : CellBase L → CellBase L)
    (hr : Continuous r) (hi : Injective r)
    (hc : ∀ x y c, r x c = r y c ↔ x c = y c) :
    let g := (code e).symm ∘ r ∘ code e
    Continuous g ∧ Injective g ∧ ∀ x y c, g x c = g y c ↔ x c = y c := by
  refine ⟨(code e).symm.continuous.comp (hr.comp (code e).continuous),
    (code e).symm.injective.comp (hi.comp (code e).injective), ?_⟩
  intro x y c
  simp only [comp_apply, decode_cell, hc, code_cell, Equiv.symm_apply_apply, Prod.mk.eta]

/-- The supplier may use any singleton index type. -/
noncomputable def singletonColumns (L : Type) [Nonempty L] [Subsingleton L] :
    OneColumn ≃ L where
  toFun _ := Classical.arbitrary L
  invFun _ := ⟨0,rfl⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

end LS.IdealPrime.Transport251
