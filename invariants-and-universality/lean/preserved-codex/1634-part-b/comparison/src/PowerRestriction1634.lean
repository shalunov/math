import OrdinaryRestriction1634
import CohenPower1634

/-! Full-algebra version of the restriction step. No cardinal bound on
the external set of all Boolean real names is needed here. A named
enumeration of the power set of ω suffices, including for a combined
forcing whose regular-open algebra is larger than the continuum. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal IU1631 IU1632 EastonGround EastonBV EastonBV.Name
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {ν κ : Cardinal.{u}}

theorem power_enumerates [Nontrivial B] (hκ : ℵ₀ ≤ κ) (h : Power B ℵ₀ κ) :
    ∃ (r : Color κ → RealName B) (f : RealName B → Index B (Color κ)),
      ∀ x i, (f x).piece i ≤ equal x (r i) := by
  have : Nonempty (Color κ) := colorNonempty hκ
  have hn : #(ULift.{u} ℕ) = #(Color (ℵ₀ : Cardinal.{u})) := by
    rw [mk_uLift,mk_nat,lift_aleph0,mk_ord_toType]
  obtain ⟨e⟩ := Cardinal.eq.mp hn
  obtain ⟨E,hE,he,_⟩ := h
  obtain ⟨t,_,ht⟩ := Raw.enumerate bot_lt_top he.ge
  let r (i : Color κ) (n : ℕ) :=
    mem (check (ordLabel (ℵ₀ : Cardinal.{u}).ord (e ⟨n⟩))) (t i)
  have chooseIndex (x : RealName B) :
      ∃ w : Index B (Color κ), ∀ i, w.piece i ≤ equal x (r i) := by
    let v (i : Color (ℵ₀ : Cardinal.{u})) := x (e.symm i).down
    have hc := ht (bitsName v)
    rw [hE,bitsName_sub,top_inf_eq] at hc
    obtain ⟨w,hw⟩ := Index.select _ hc
    refine ⟨w,fun i => le_iInf fun n => ?_⟩
    have hi := hw i
    rw [top_inf_eq,beq_iff] at hi
    have eq : mem (check (ordLabel (ℵ₀ : Cardinal.{u}).ord (e ⟨n⟩))) (bitsName v) = x n := by
      rw [bitsName_mem]
      simp only [v,Equiv.symm_apply_apply]
    rw [← eq]
    exact le_inf (le_himp_iff.mpr (mem_congr_set (hi.trans inf_le_left)))
      (le_himp_iff.mpr (mem_congr_set (hi.trans inf_le_right)))
  choose f hf using chooseIndex
  exact ⟨r,f,hf⟩

theorem cell_eq_local (r : Color κ → RealName B) (f : RealName B → Index B (Color κ))
    (hf : ∀ x i, (f x).piece i ≤ equal x (r i)) (F : Decoder B) (x y : RealName B) :
    respects F ≤ same (cell (fun i j => F (r i) (r j) 0) (f x) (f y)) (F x y 0) := by
  have he (i j : Color κ) : respects F ⊓ ((f x).piece i ⊓ (f y).piece j) ≤
      same (F x y 0) (F (r i) (r j) 0) :=
    (le_inf inf_le_left (inf_le_right.trans (inf_le_inf (hf x i) (hf y j)))).trans
      ((le_himp_iff.mp ((((iInf_le _ x).trans (iInf_le _ (r i))).trans
        (iInf_le _ y)).trans (iInf_le _ (r j)))).trans (iInf_le _ 0))
  apply le_inf
  · apply le_himp_iff.mpr
    unfold cell
    rw [inf_iSup_eq]
    refine iSup_le fun i => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun j => ?_
    rw [← inf_assoc]
    exact le_himp_iff.mp ((he i j).trans inf_le_right)
  · apply le_himp_iff.mpr
    rw [← inf_top_eq (respects F ⊓ F x y 0),← (f x).total,inf_iSup_eq]
    refine iSup_le fun i => ?_
    rw [← inf_top_eq ((respects F ⊓ F x y 0) ⊓ (f x).piece i),← (f y).total,inf_iSup_eq]
    refine iSup_le fun j => le_iSup_of_le i (le_iSup_of_le j ?_)
    have hw := le_himp_iff.mp ((he i j).trans inf_le_left)
    exact le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
      ((le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
          (le_inf (inf_le_left.trans inf_le_right) inf_le_right))
        (inf_le_left.trans (inf_le_left.trans inf_le_right))).trans hw)

theorem power_restriction [Nontrivial B] (hκ : ℵ₀ ≤ κ) (hνκ : ν ≤ κ) (h : Power B ℵ₀ κ) :
    abstractTruth κ B ≤ binaryRestriction κ ν B := by
  classical
  obtain ⟨r,f,hf⟩ := power_enumerates hκ h
  obtain ⟨d⟩ := (Cardinal.le_def (Color ν) (Color κ)).mp
    ((mk_ord_toType ν).trans_le (hνκ.trans_eq (mk_ord_toType κ).symm))
  rw [← restriction_eq B hκ hνκ]
  refine iSup_le fun F => le_iSup_of_le (fun i j => F (r i) (r j) 0) (le_iInf fun a => ?_)
  let b (i k : Color κ) (_ : ℕ) := Function.extend d (a i) (fun _ => ⊥) k
  have hb (i : Color κ) (j : Color ν) : b i (d j) 0 = a i j := d.injective.extend_apply _ _ _
  refine (inf_le_inf_left (respects F) (iInf_le _ b)).trans ?_
  rw [inf_iSup_eq]
  refine iSup_le fun x => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun y => le_iSup_of_le (f ∘ x)
    (le_iSup_of_le (fun j => f (y (d j))) (le_iInf fun i => le_iInf fun j => ?_))
  have h1 := cell_eq_local r f hf F (x i) (y (d j))
  have h2 : (⨅ i, ⨅ j, equal (F (x i) (y j)) (b i j)) ≤ same (F (x i) (y (d j)) 0) (a i j) := by
    rw [← hb i j]
    exact ((iInf_le _ i).trans (iInf_le _ (d j))).trans (iInf_le _ 0)
  refine le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
  · exact (le_inf (inf_le_left.trans inf_le_right)
      ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
        (le_himp_iff.mp (h1.trans inf_le_left)))).trans (le_himp_iff.mp (h2.trans inf_le_left))
  · exact (le_inf (inf_le_left.trans inf_le_left)
      ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans
        (le_himp_iff.mp (h2.trans inf_le_right)))).trans (le_himp_iff.mp (h1.trans inf_le_right))

end IU1634.Borel
#print axioms IU1634.Borel.power_restriction
