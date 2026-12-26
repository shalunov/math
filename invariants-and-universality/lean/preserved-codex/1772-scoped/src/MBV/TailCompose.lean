import MBV.TailEntry

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
noncomputable section
universe u
namespace MixedBV
open EastonGround
variable {P X Y : Type u} [Preorder P]

/-- On the event selecting row y, the composed read comes from that row. -/
theorem Functional.at_row {f : Y → Y → PosetRO P} {m : X → Y → PosetRO P}
    (hm : Functional m) (x : X) (y z : Y) :
    m x y ⊓ (⨆ w, m x w ⊓ f w z) ≤ f y z :=
  (GlobalCover.on_piece (hm.2 x) (fun w => f w z) y).le.trans inf_le_right

/-- Following a functional row selection by a functional table gives
one total, single-valued read. -/
theorem Functional.after {f : Y → Y → PosetRO P} (ff : Functional f)
    {m : X → Y → PosetRO P} (hm : Functional m) :
    Functional (fun x z => ⨆ y, m x y ⊓ f y z) := by
  constructor
  · intro x
    rw [iSup_comm]
    simp only [← inf_iSup_eq,ff.1,inf_top_eq,hm.1]
  · intro x z t ne
    rw [disjoint_iff]
    apply GlobalCover.cover_ext (hm.1 x)
    intro y
    rw [inf_bot_eq]
    apply bot_unique
    apply le_trans _ (disjoint_iff_inf_le.mp (ff.2 y z t ne))
    exact le_inf ((inf_le_inf le_rfl inf_le_left).trans (hm.at_row x y z))
      ((inf_le_inf le_rfl inf_le_right).trans (hm.at_row x y t))

#print axioms Functional.after
#print axioms Functional.at_row
end MixedBV
end
