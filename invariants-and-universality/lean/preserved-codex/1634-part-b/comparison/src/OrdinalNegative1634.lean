import NegativeTables1634
import OrdinalSquare1634

/-! §16.3.4(b). Restrict the ordinal-square decoder to two fixed output
colours. Every Boolean-valued binary guest has a two-colour name.
The same construction works on the preparation and after the Cohen step. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order IU1631 IU1632 EastonGround Borel OrdinalMatrix
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {κ ν θ : Cardinal.{u}}

namespace OrdinalMatrix

def bitPartition (b : B) : Index B (ULift.{u} Bool) where
  piece k := if k.down then b else bᶜ
  total := by
    apply top_unique
    exact sup_compl_eq_top.ge.trans (sup_le
      (le_iSup_of_le ⟨true⟩ le_rfl) (le_iSup_of_le ⟨false⟩ le_rfl))
  apart := by
    rintro ⟨i⟩ ⟨j⟩ h
    cases i <;> cases j
    · exact (h rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (h rfl).elim

def bitColour (c d : C κ) (b : B) : Index B (C κ) :=
  (bitPartition b).mix (fun k => pureColor B (if k.down then c else d))

theorem bitColour_read {c d : C κ} (h : c ≠ d) (b : B) : (bitColour c d b).piece c = b := by
  refine le_antisymm (iSup_le fun k => ?_) (le_iSup_of_le ⟨true⟩ ?_)
  · rcases k with ⟨_ | _⟩
    · exact inf_le_right.trans ((pure_away B h.symm).le.trans bot_le)
    · exact inf_le_left
  · change b ≤ b ⊓ (pureColor B c).piece c
    rw [pureColor_at,inf_top_eq]

theorem agree_bit (x y : Index B (C κ)) (c : C κ) :
    x.agree y ≤ same (x.piece c) (y.piece c) := by
  refine iSup_le fun k => le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
  · rcases eq_or_ne k c with rfl | h
    · exact inf_le_left.trans inf_le_right
    · exact (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
        ((x.apart h).le_bot.trans bot_le)
  · rcases eq_or_ne k c with rfl | h
    · exact inf_le_left.trans inf_le_left
    · exact (le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans
        ((y.apart h).le_bot.trans bot_le)

/-- Labels can still use every ordinal. The fixed output test reads just
the coefficient of c, including when the guest is only locally a one. -/
theorem bit_valid {c d : C κ} (h : c ≠ d) (H : Mat κ B) (a : C κ → C κ → B)
    (f g : Lab κ B) :
    valid H (fun i j => bitColour c d (a i j)) f g ≤
      ⨅ i, ⨅ j, same (cell (fun x y => (H x y).piece c) (f i) (g j)) (a i j) := by
  let p := valid H (fun i j => bitColour c d (a i j)) f g
  refine le_iInf fun i => le_iInf fun j => ?_
  have split : p = ⨆ x, ⨆ y, p ⊓ ((f i).piece x ⊓ (g j).piece y) := by
    simp only [← inf_iSup_eq,Index.total,inf_top_eq]
  change p ≤ _
  rw [split]
  refine iSup_le fun x => iSup_le fun y => ?_
  let r := p ⊓ ((f i).piece x ⊓ (g j).piece y)
  have hv : r ≤ (H x y).agree (bitColour c d (a i j)) :=
    le_himp_iff.mp ((((iInf_le _ i).trans (iInf_le _ j)).trans (iInf_le _ x)).trans (iInf_le _ y))
  have hb := hv.trans (agree_bit _ _ c)
  rw [bitColour_read h] at hb
  have hc := fixed_cell (fun k l => (H k l).piece c) (f i) (g j) x y
  have he := (local_same (show r ≤ _ from inf_le_right.trans hc)).trans (local_same hb)
  exact le_inf (le_himp_iff.mpr (he.le.trans inf_le_right))
    (le_himp_iff.mpr (he.ge.trans inf_le_right))

end OrdinalMatrix

theorem ordinalSquare_to_ordinary (B : Type u) [CompleteBooleanAlgebra B] (hκ : ℵ₀ ≤ κ) :
    ordinalSquare κ B ≤ ordinaryRestriction κ κ B := by
  have : Nontrivial (C κ) := one_lt_iff_nontrivial.mp
    ((one_lt_aleph0.trans_le hκ).trans_eq (mk_ord_toType κ).symm)
  obtain ⟨c,d,h⟩ := exists_pair_ne (C κ)
  refine iSup_le fun H => le_iSup_of_le (fun x y => (H x y).piece c) (le_iInf fun a => ?_)
  exact (iInf_le _ (fun i j => bitColour c d (a i j))).trans
    (iSup_mono fun f => iSup_mono fun g => bit_valid h H a f g)

theorem tables_no_ordinal {P : Type u} [Preorder P]
    (hκ : ℵ₀ ≤ κ) (hνκ : ν ≤ κ) (hθ : κ < θ) (h : IU1635.Tables P κ θ ν) :
    ordinalSquare κ (PosetRO P) = ⊥ ∧
    (faces 1 κ).listTruth (PosetRO P) κ (1 : Cardinal.{u}).ord = ⊥ := by
  have hs := bot_unique (((ordinalSquare_to_ordinary (PosetRO P) hκ).trans
    (square_to_ordinary _ hνκ)).trans_eq (tables_no_ordinary hκ hθ h))
  exact ⟨hs,(listTruth_eq_ordinalSquare _ hκ).trans hs⟩

/-- Both nominal orders of §16.3.5(a), with and without Cohen reals.
The single named list has Boolean value zero on each order. -/
theorem negativeOrdinals (h : IU1635.Negative K2.{u} K3 K1) :
    (ordinalSquare K2 (PosetRO (IU1635.Q K2.{u} K3 K1)) = ⊥ ∧
      (faces 1 K2).listTruth (PosetRO (IU1635.Q K2.{u} K3 K1)) K2 (1 : Cardinal.{u}).ord = ⊥) ∧
    (ordinalSquare K2 (PosetRO (IU1635.WithReals K2.{u} K3 K1)) = ⊥ ∧
      (faces 1 K2).listTruth (PosetRO (IU1635.WithReals K2.{u} K3 K1)) K2
        (1 : Cardinal.{u}).ord = ⊥) :=
  ⟨tables_no_ordinal inf2 (le_succ K1) (lt_succ K2) h.1,
    tables_no_ordinal inf2 (le_succ K1) (lt_succ K2) h.2.1⟩

end IU1634
#print axioms IU1634.ordinalSquare_to_ordinary
#print axioms IU1634.tables_no_ordinal
#print axioms IU1634.negativeOrdinals
