import MBV.BdLayoutWords

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
open scoped Classical
namespace Wood
variable {θ : Cardinal.{u}}
local notation "S" => DeltaCount.Stage
local notation "T" => S (succ θ)
local notation "A" => S θ
local notation "Y" => Table P ρ θ
local notation "Z" => List A × Wood.Field ρ θ

/-- A single table encodes every local path and field. Choose the least
label agreeing on the whole table, on each Boolean piece. -/
theorem bodies_exist (hi : ℵ₀ ≤ θ) (size : #(DegCode ρ) ≤ θ) (bank : Bank P θ (succ θ)) :
    Nonempty (Bodies P ρ θ) := by
  have words : #(List A) ≤ θ :=
    (mk_list_le_max _).trans (max_le hi (mk_ord_toType θ).le)
  have fields : #(Wood.Field ρ θ) ≤ θ := by
    unfold Wood.Field
    simp only [mk_sum,Cardinal.lift_id]
    exact Cardinal.add_le_of_le hi size (mk_ord_toType θ).le
  have code : #Z ≤ #A := by
    simp only [mk_prod,Cardinal.lift_id]
    exact ((mul_le_mul' words fields).trans_eq
      ((mul_eq_max hi hi).trans (max_self θ))).trans_eq (mk_ord_toType θ).symm
  obtain ⟨e⟩ := (Cardinal.le_def Z A).mp code
  obtain ⟨M,small,dense⟩ := bank
  obtain ⟨ix⟩ := (Cardinal.le_def M T).mp (small.trans_eq (mk_ord_toType _).symm)
  let row (g : M) : Y := fun w a => g.val (e (w,a))
  let data : T → Y := Function.extend ix row (fun _ _ _ => ⊥)
  have member (g : M) : data (ix g) = row g :=
    ix.injective.extend_apply row (fun _ _ _ => ⊥) g
  let agree (F : Y) (t : T) : B :=
    ⨆ c : {c : B // ∀ w a, c ⊓ F w a = c ⊓ data t w a}, c.val
  have full (F : Y) : (⨆ t, agree F t) = ⊤ := by
    apply top_unique
    apply le_of_positive_dense
    intro p _
    let bits (z : Z) := F z.1 z.2
    obtain ⟨q,hq,g,hg,h⟩ := dense (Function.extend e bits (fun _ => ⊥)) p
    let m : M := ⟨g,hg⟩
    have eq (w : List A) (a : Wood.Field ρ θ) :
        condition q ⊓ F w a = condition q ⊓ data (ix m) w a := by
      have hwa := h (e (w,a))
      rw [e.injective.extend_apply] at hwa
      rw [member]
      exact hwa
    refine ⟨q,hq,(condition_le_iff _ _).mp (le_iSup_of_le (ix m) ?_)⟩
    unfold agree
    exact le_iSup (fun c : {c : B // ∀ w a, c ⊓ F w a = c ⊓ data (ix m) w a} => c.val)
      ⟨condition q,eq⟩
  let pick (F : Y) := leastRead (agree F)
  refine ⟨⟨data,pick,fun F => (leastRead_cover _).trans (full F),
    fun _ _ _ ne => leastRead_disjoint _ ne,?_⟩⟩
  intro F t w a
  have fixed : agree F t ⊓ F w a = agree F t ⊓ data t w a := by
    unfold agree
    rw [iSup_inf_eq,iSup_inf_eq]
    exact iSup_congr fun c => c.property w a
  have le : pick F t ≤ agree F t := inf_le_left
  simpa only [← inf_assoc,inf_eq_left.mpr le] using congrArg (pick F t ⊓ ·) fixed

#check bodies_exist
#print axioms bodies_exist
end Wood
end MixedBV
end
