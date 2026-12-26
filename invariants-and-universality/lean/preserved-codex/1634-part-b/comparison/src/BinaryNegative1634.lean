import Comparison1634

/-! §16.3.4(b). Binary targets and arbitrary Cantor-real labels.
Below every Boolean condition a genuine decoder is required to respect
equality of its two inputs. No measurability is imposed. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal Order IU1631 IU1632 EastonGround
universe u
variable {κ ν : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]

def binaryRespects (T : Test B) : B :=
  ⨅ x, ⨅ x', ⨅ y, ⨅ y', (equal x x' ⊓ equal y y') ⇨ same (T x y) (T x' y')

def realBinaryTruth (κ ν : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] : B :=
  ⨆ T : Test B, binaryRespects T ⊓
    ⨅ a : Color κ → Color ν → B, ⨆ f : Color κ → RealName B, ⨆ g : Color ν → RealName B,
      ⨅ i, ⨅ j, same (T (f i) (g j)) (a i j)

theorem binary_respects_repeat (T : Test B) :
    binaryRespects T ≤ respects (fun x y _ => T x y) := by
  refine le_iInf fun x => le_iInf fun x' => le_iInf fun y => le_iInf fun y' => ?_
  refine le_himp_iff.mpr (le_iInf fun _ => ?_)
  exact le_himp_iff.mp ((((iInf_le _ x).trans (iInf_le _ x')).trans
    (iInf_le _ y)).trans (iInf_le _ y'))

theorem realBinary_of_abstract (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] :
    abstractTruth κ B ≤ realBinaryTruth κ κ B := by
  refine iSup_le fun F => le_iSup_of_le (fun x y => F x y 0) ?_
  refine inf_le_inf ?_ (covers_to_binary F 0)
  refine le_iInf fun x => le_iInf fun x' => le_iInf fun y => le_iInf fun y' =>
    le_himp_iff.mpr ?_
  exact (le_himp_iff.mp ((((iInf_le _ x).trans (iInf_le _ x')).trans
    (iInf_le _ y)).trans (iInf_le _ y'))).trans (iInf_le _ 0)

/-- A single enumeration of all real names is chosen before either the
guest or its labels. The selected ordinal names can vary locally. -/
theorem realBinary_to_ordinary (ν : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (h : Power B ℵ₀ κ) :
    realBinaryTruth κ ν B ≤ ordinaryRestriction κ ν B := by
  rcases subsingleton_or_nontrivial B with hs | hn
  · exact (Subsingleton.elim _ _).le
  obtain ⟨r,f,hf⟩ := power_enumerates hκ h
  refine iSup_le fun T => le_iSup_of_le (fun i j => T (r i) (r j)) (le_iInf fun a => ?_)
  refine (inf_le_inf_left (binaryRespects T) (iInf_le _ a)).trans ?_
  rw [inf_iSup_eq]
  refine iSup_le fun x => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun y => le_iSup_of_le (f ∘ x)
    (le_iSup_of_le (f ∘ y) (le_iInf fun i => le_iInf fun j => ?_))
  have h1 := (binary_respects_repeat T).trans
    (cell_eq_local r f hf (fun a b _ => T a b) (x i) (y j))
  have h2 : (⨅ k, ⨅ l, same (T (x k) (y l)) (a k l)) ≤ same (T (x i) (y j)) (a i j) :=
    (iInf_le _ i).trans (iInf_le _ j)
  refine le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
  · exact (le_inf (inf_le_left.trans inf_le_right)
      ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
        (le_himp_iff.mp (h1.trans inf_le_left)))).trans (le_himp_iff.mp (h2.trans inf_le_left))
  · exact (le_inf (inf_le_left.trans inf_le_left)
      ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans
        (le_himp_iff.mp (h2.trans inf_le_right)))).trans (le_himp_iff.mp (h1.trans inf_le_right))

/-- Extend a guest to a full square and restrict the second labelling. -/
theorem square_to_ordinary (B : Type u) [CompleteBooleanAlgebra B] (hνκ : ν ≤ κ) :
    ordinaryRestriction κ κ B ≤ ordinaryRestriction κ ν B := by
  classical
  obtain ⟨d⟩ := (Cardinal.le_def (Color ν) (Color κ)).mp
    ((mk_ord_toType ν).trans_le (hνκ.trans_eq (mk_ord_toType κ).symm))
  refine iSup_mono fun H => le_iInf fun a => ?_
  let b (i : Color κ) := Function.extend d (a i) (fun _ => ⊥)
  have hb (i : Color κ) (j : Color ν) : b i (d j) = a i j := d.injective.extend_apply _ _ _
  refine (iInf_le _ b).trans (iSup_le fun x => iSup_le fun y => le_iSup_of_le x
    (le_iSup_of_le (y ∘ d) (le_iInf fun i => le_iInf fun j => ?_)))
  rw [← hb i j]
  exact (iInf_le _ i).trans (iInf_le _ (d j))

end IU1634.Borel
#print axioms IU1634.Borel.realBinary_of_abstract
#print axioms IU1634.Borel.realBinary_to_ordinary
#print axioms IU1634.Borel.square_to_ordinary
