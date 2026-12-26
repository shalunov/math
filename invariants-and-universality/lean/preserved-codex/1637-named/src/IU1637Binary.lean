import IU1637Omitted
import ExactTransfer1631

/-!
# Binary relations on a checked ordinal square

A name need only be a relation on the context under consideration.  Its
Boolean matrix then determines it up to equality on that same context.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

universe u
namespace IU1637.Normal
open Cardinal Order Set EastonGround EastonBV EastonBV.Name IU1637Cohen IU1631 IU1632

variable {P : Type u} [Preorder P] {c : Cardinal.{u}} {p : PosetRO P}
  {H K : Name (PosetRO P)}

noncomputable def point (P : Type u) [Preorder P] {c : Cardinal.{u}} (i j : Carrier c) :
    Name (PosetRO P) :=
  pair (check (ordLabel c.ord i)) (check (ordLabel c.ord j))

noncomputable def matrix (c : Cardinal.{u}) (H : Name (PosetRO P)) : Table P c :=
  fun i j => mem (point P i j) H

noncomputable def valid (c : Cardinal.{u}) (H : Name (PosetRO P)) : PosetRO P :=
  ⨅ z : Name (PosetRO P), mem z H ⇨ ⨆ i : Carrier c, ⨆ j : Carrier c, beq z (point P i j)

/-- The canonical graph name represents every Boolean matrix, including
the empty square. -/
theorem matrix_code (A : Table P c) : ∃ H : Name (PosetRO P), valid c H = ⊤ ∧ matrix c H = A := by
  refine ⟨graphMatrix (ordLabel c.ord) A, top_unique ?_, ?_⟩
  · refine le_iInf fun z => le_himp_iff.mpr ?_
    rw [top_inf_eq]
    change (⨆ ij : Carrier c × Carrier c, A ij.1 ij.2 ⊓ beq z (point P ij.1 ij.2)) ≤ _
    exact iSup_le fun ij => le_iSup_of_le ij.1 (le_iSup_of_le ij.2 inf_le_right)
  · funext i j
    exact ground_graphMatrix_read (ordLabel c.ord) (ordLabel_inj c.ord) A i j

theorem matrix_congr (c : Cardinal.{u}) (h : p ≤ beq H K) (i j : Carrier c) :
    p ⊓ matrix c H i j = p ⊓ matrix c K i j :=
  name_mem_context h (point P i j)

theorem valid_congr (h : p ≤ beq H K) (hv : p ≤ valid c H) : p ≤ valid c K := by
  refine le_iInf fun z => le_himp_iff.mpr ?_
  rw [← name_mem_context h z]
  exact le_himp_iff.mp (hv.trans (iInf_le _ z))

/-- A locally valid name is determined by its entries at checked pairs.
The argument also applies to arbitrary mixed names for members. -/
theorem matrix_ext (hh : p ≤ valid c H) (hk : p ≤ valid c K)
    (he : ∀ i j, p ⊓ matrix c H i j = p ⊓ matrix c K i j) : p ≤ beq H K := by
  have step (X Y : Name (PosetRO P)) (hx : p ≤ valid c X)
      (heq : ∀ i j, p ⊓ matrix c X i j = p ⊓ matrix c Y i j) (z : Name (PosetRO P)) :
      p ⊓ mem z X ≤ mem z Y := by
    have hcov : p ⊓ mem z X ≤ ⨆ i : Carrier c, ⨆ j : Carrier c, beq z (point P i j) :=
      le_himp_iff.mp (hx.trans (iInf_le _ z))
    refine (le_inf le_rfl hcov).trans ?_
    rw [inf_iSup_eq]
    refine iSup_le fun i => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun j => ?_
    have hc : (p ⊓ mem z X) ⊓ beq z (point P i j) ≤ p ⊓ matrix c X i j :=
      le_inf (inf_le_left.trans inf_le_left)
        ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (mem_congr_item _ _ _))
    rw [heq] at hc
    exact (le_inf (inf_le_right.trans (beq_symm z (point P i j)).le)
      (hc.trans inf_le_right)).trans (mem_congr_item _ _ _)
  exact ext_le (step H K hh he) (step K H hk fun i j => (he i j).symm)

end IU1637.Normal
