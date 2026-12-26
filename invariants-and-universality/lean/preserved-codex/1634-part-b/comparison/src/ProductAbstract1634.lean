import OrdinalSquare1634
import ProductReals1634

/-! The abstract decoder of the second ending on the complete product.
The intermediate square may be a new W-name. Its Boolean truth in the
left factor is carried into the product, even when that truth is local. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal EastonGround IU1631 IU1632 OrdinalMatrix
universe u
variable {P : Type u} [Preorder P] {κ : Cardinal.{u}}
variable {B : Type u} [CompleteBooleanAlgebra B]

theorem lift_agree (a b : Index (PosetRO P) (C κ)) :
    leftLift (Add κ) (a.agree b) = (leftIndex (Add κ) a).agree (leftIndex (Add κ) b) := by
  rw [Index.agree, leftLift_iSup]
  rfl

theorem blendedEvaluation (r : C κ → RealName B) (hr : ∀ i j, i ≠ j → equal (r i) (r j) = ⊥)
    (D : C κ → C κ → RealName B) (a b : Index B (C κ)) (x y : C κ) :
    a.piece x ⊓ b.piece y ≤ equal (extendSquare r D (blend a r) (blend b r)) (D x y) := by
  have h := (extendSquare_respects r D).ge
  have hv := le_himp_iff.mp ((((h.trans (iInf_le _ (blend a r))).trans
    (iInf_le _ (r x))).trans (iInf_le _ (blend b r))).trans (iInf_le _ (r y)))
  rw [extendSquare_at r hr D] at hv
  exact (le_inf le_top (inf_le_inf (blend_at a r x) (blend_at b r y))).trans hv

theorem decodeProduct (r : C κ → RealName (Both P κ))
    (hr : ∀ i j, i ≠ j → equal (r i) (r j) = ⊥)
    (v : C κ → RealName (Both P κ))
    (G A : Mat κ (PosetRO P)) (f g : Lab κ (PosetRO P)) (i j : C κ)
    (w : RealName (Both P κ)) (hw : ∀ k, leftLift (Add κ) ((A i j).piece k) ≤ equal w (v k)) :
    leftLift (Add κ) (valid G A f g) ≤ equal
      (extendSquare r (fun x y => blend (leftIndex (Add κ) (G x y)) v)
        (blend (leftIndex (Add κ) (f i)) r) (blend (leftIndex (Add κ) (g j)) r)) w := by
  let l := leftIndex (P := P) (K := C κ) (Add κ)
  have hA : (⊤ : Both P κ) ≤ equal (blend (l (A i j)) v) w := by
    refine (l (A i j)).total.ge.trans (iSup_le fun k => ?_)
    exact eq_trans (blend_at _ _ k) (eq_rev (hw k))
  let p := leftLift (Add κ) (valid G A f g)
  change p ≤ _
  rw [← inf_top_eq p, ← (l (f i)).total, inf_iSup_eq]
  refine iSup_le fun x => ?_
  rw [← inf_top_eq (p ⊓ _), ← (l (g j)).total, inf_iSup_eq]
  refine iSup_le fun y => ?_
  rw [inf_assoc]
  refine eq_trans (inf_le_right.trans (blendedEvaluation r hr _ (l (f i)) (l (g j)) x y))
    (eq_trans ?_ (le_top.trans hA))
  refine le_trans ?_ (blend_congr (l (G x y)) (l (A i j)) v)
  rw [← lift_agree]
  have hxy : valid G A f g ≤ ((f i).piece x ⊓ (g j).piece y) ⇨ (G x y).agree (A i j) :=
    (((iInf_le _ i).trans (iInf_le _ j)).trans (iInf_le _ x)).trans (iInf_le _ y)
  exact leftLift_mono (Add κ) (le_himp_iff.mp hxy)

theorem product_abstract [Nonempty P] (hP : SparseSpectrum.ClosedBelow K1 P)
    (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) :
    leftLift (Add κ) ((faces 1 κ).listTruth (PosetRO P) κ (1 : Cardinal.{u}).ord) ≤
      abstractTruth κ (Both P κ) := by
  obtain ⟨r,hr⟩ := productSeparated P κ
  obtain ⟨v,hv⟩ := productRoster hP hκ hp
  rw [listTruth_eq_ordinalSquare _ hκ, ordinalSquare, leftLift_iSup]
  refine iSup_le fun G => ?_
  let l := leftIndex (P := P) (K := C κ) (Add κ)
  let D (x y : C κ) := blend (l (G x y)) v
  refine le_iSup_of_le (extendSquare r D) (le_inf (le_top.trans (extendSquare_respects r D).ge)
    (le_iInf fun a => ?_))
  choose A hA using fun i j => hv (a i j)
  refine (leftLift_mono (Add κ) (iInf_le _ A)).trans ?_
  rw [leftLift_iSup]
  refine iSup_le fun f => ?_
  rw [leftLift_iSup]
  exact iSup_le fun g => le_iSup_of_le (fun i => blend (l (f i)) r)
    (le_iSup_of_le (fun j => blend (l (g j)) r)
      (le_iInf fun i => le_iInf fun j => decodeProduct r hr v G A f g i j _ (hA i j)))

end IU1634.Borel
#print axioms IU1634.Borel.product_abstract
