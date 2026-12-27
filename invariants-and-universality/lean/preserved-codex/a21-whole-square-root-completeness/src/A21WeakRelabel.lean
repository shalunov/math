import A21WeakSquare
import IUAppendixA21MeasureReturn
import Mathlib.Tactic.FinCases

open Set Filter MeasureTheory Function
open IUAppendixA21TowerAlgebra IUAppendixA21TowerMeasure IUAppendixA21MeasureSwap
open scoped ENNReal Topology
noncomputable section
namespace A21Weak

variable {X : Type*} [MeasurableSpace X]

abbrev PaperCarrier (X : Type*) := Sum (X × Bool) (X × Bool)

def paperTag : PaperCarrier X → Fin 4 × X
  | .inl (x, false) => (0,x)
  | .inl (x, true) => (1,x)
  | .inr (x, false) => (2,x)
  | .inr (x, true) => (3,x)

def tagPaper (z : Fin 4 × X) : PaperCarrier X :=
  if z.1 = 0 then .inl (z.2,false) else
  if z.1 = 1 then .inl (z.2,true) else
  if z.1 = 2 then .inr (z.2,false) else .inr (z.2,true)

omit [MeasurableSpace X] in
theorem paperTag_left : LeftInverse (tagPaper (X := X)) paperTag := by
  rintro (⟨x,b⟩|⟨x,b⟩) <;> cases b <;> simp [paperTag,tagPaper]

omit [MeasurableSpace X] in
theorem paperTag_right : RightInverse (tagPaper (X := X)) paperTag := by
  rintro ⟨j,x⟩
  fin_cases j <;> simp [paperTag,tagPaper]

theorem measurable_paperTag : Measurable (paperTag (X := X)) := by
  let l : Bool → Fin 4 := fun b => if b then 1 else 0
  let r : Bool → Fin 4 := fun b => if b then 3 else 2
  have hm (f : Bool → Fin 4) : Measurable (fun z : X × Bool => (f z.2,z.1)) :=
    ((measurable_of_countable f).comp measurable_snd).prodMk measurable_fst
  convert (hm l).sumElim (hm r) using 1
  funext z
  rcases z with ⟨x,b⟩|⟨x,b⟩ <;> cases b <;> rfl

theorem measurable_tagPaper : Measurable (tagPaper (X := X)) := by
  apply measurable_from_prod_countable_right
  intro j
  fin_cases j <;> simp [tagPaper] <;> fun_prop

def paperTagEquiv : PaperCarrier X ≃ᵐ (Fin 4 × X) where
  toFun := paperTag
  invFun := tagPaper
  left_inv := paperTag_left
  right_inv := paperTag_right
  measurable_toFun := measurable_paperTag
  measurable_invFun := measurable_tagPaper

def paperLaw (μ : Measure X) : Measure (PaperCarrier X) :=
  disjointLaw (towerLaw μ) (towerLaw μ)

theorem preserves_paperTag (μ : Measure X) : MeasurePreserving paperTag (paperLaw μ) (law μ) := by
  refine ⟨measurable_paperTag, Measure.ext (fun A hA => ?_)⟩
  have hL : MeasurableEmbedding (@Sum.inl (X × Bool) (X × Bool)) :=
    ⟨Sum.inl_injective,measurable_inl,fun _ hs => hs.inl_image⟩
  have hR : MeasurableEmbedding (@Sum.inr (X × Bool) (X × Bool)) :=
    ⟨Sum.inr_injective,measurable_inr,fun _ hs => hs.inr_image⟩
  rw [Measure.map_apply measurable_paperTag hA,tag_eval μ hA,tsum_fintype,Fin.sum_univ_four]
  simp only [paperLaw, disjointLaw, towerLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    hL.map_apply,hR.map_apply]
  change (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * (μ.map (fun x => (x,false))) (Sum.inl ⁻¹' paperTag ⁻¹' A) +
      (2 : ℝ≥0∞)⁻¹ * (μ.map (fun x => (x,true))) (Sum.inl ⁻¹' paperTag ⁻¹' A)) +
    (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * (μ.map (fun x => (x,false))) (Sum.inr ⁻¹' paperTag ⁻¹' A) +
      (2 : ℝ≥0∞)⁻¹ * (μ.map (fun x => (x,true))) (Sum.inr ⁻¹' paperTag ⁻¹' A)) = _
  simp only [(measurableEmbedding_prod_mk_right false).map_apply,
    (measurableEmbedding_prod_mk_right true).map_apply]
  change (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * μ (slice A 0) +
      (2 : ℝ≥0∞)⁻¹ * μ (slice A 1)) +
    (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * μ (slice A 2) +
      (2 : ℝ≥0∞)⁻¹ * μ (slice A 3)) = _
  have hh : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num))]
    norm_num
  simp only [mul_add, ← mul_assoc, hh]
  ac_rfl

def equivAsAuto (T : X ≃ X) : Auto X X := ⟨T,T.symm,T.left_inv,T.right_inv⟩

omit [MeasurableSpace X] in
theorem actual_towers_relabel (T : X ≃ X) (z : PaperCarrier X) :
    paperTag (disjoint (tower (equivAsAuto T)) (tower (equivAsAuto T.symm)) z) =
      skew printedTag (fun i => printedFibres T i) (paperTag z) := by
  rcases z with ⟨x,b⟩|⟨x,b⟩ <;> cases b <;>
    simp [paperTag,disjoint,tower,equivAsAuto,skew,printedTag,printedFibres,Equiv.swap_apply_def]

theorem relabel_rootable (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ X)
    (hT : MeasurePreserving T μ μ) (hI : MeasurePreserving T.symm μ μ) :
    AESquare (law μ) (skew printedTag (fun i => printedFibres T i)) ↔
    AESquare (paperLaw μ) (disjoint (tower (equivAsAuto T)) (tower (equivAsAuto T.symm))) := by
  have he := preserves_paperTag μ
  have hq := MeasurePreserving.symm (paperTagEquiv (X := X)) he
  have hh := preserves_skew μ printedTag (printed_fibres_preserving hT hI)
  have hconj :
      tagPaper ∘ skew printedTag (fun i => printedFibres T i) ∘ paperTag =
        disjoint (tower (equivAsAuto T)) (tower (equivAsAuto T.symm)) := by
    funext z
    change tagPaper (skew printedTag (fun i => printedFibres T i) (paperTag z)) = _
    rw [← actual_towers_relabel, paperTag_left]
  exact hconj ▸ (aeSquare_transport hh hq he paperTag_left
    (ae_of_all _ paperTag_right)).symm

end A21Weak

