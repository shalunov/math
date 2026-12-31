import Lipecki2015.Affine
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments Phi26
namespace Lipecki2015
set_option maxHeartbeats 70000
variable {S X Y : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [MeasurableSpace S] [BorelSpace S] [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
set_option maxSynthPendingDepth 5

variable {Ω : Type*} {A B : ConcreteSetAlgebra Ω}
  {c d : FinitePositiveEventCharge A} {i : A.events ⊆ B.events}
  {b : RawStoneSpace A → ℝ≥0∞}

def IsRank (c : FinitePositiveEventCharge A) (i : A.events ⊆ B.events)
    (N : RawStoneSpace A → ℕ) : Prop :=
  Measurable N ∧ (∀ᵐ x ∂law c, 0 < N x) ∧
    ∀ j, ObservationRankLevel (Family.read (c := c) (i := i)) (rawStoneRestrict A i)
      (law c) {C | MeasurableSet C} j {x | j ≤ N x}

theorem rank_bound (c : FinitePositiveEventCharge A) (i : A.events ⊆ B.events)
    (hw : IsCompact (rawExtensionBanachWeakBody c i)) :
    ∃ N, IsRank c i N ∧ ∃ y : Family c i,
      ∀ x : Family c i, x.read.withDensity (reciprocal N ∘ rawStoneRestrict A i) ≤ y.read := by
  let P := Family.read (c := c) (i := i)
  let p := rawStoneRestrict A i
  have hp := p.continuous.measurable
  have m : ∀ x, (P x).map p = law c := Family.marginal
  have full := (Family.all c i).complete
  obtain ⟨R,r,q,N,hN,⟨M⟩⟩ := dominationModel_exists P hp (law c) m full
  have hu := zero_infinite hp full hw M
  obtain ⟨pos,upper⟩ := reciprocal_bound hp m full M hu
  refine ⟨N,⟨M.measurableN,pos,?_⟩,upper⟩
  intro j
  have a : MeasurableSet {x | j ≤ N x} :=
    M.measurableN (Set.to_countable {n : ℕ | j ≤ n}).measurableSet
  refine ⟨a,fun D z => ?_⟩
  rw [← (q j).2 D z]
  let L := ⋃ n, R n \ R (n+1)
  have hl : ∀ᵐ x ∂law c, x ∈ L := ae_iff.mpr (Measure.restrict_eq_zero.mp
    (M.complements.trans (Measure.restrict_eq_zero.mpr hu)))
  have eq : D ∩ {x | j ≤ N x} =ᵐ[law c] D ∩ R j := by
    filter_upwards [hl] with x l
    obtain ⟨a,b⟩ := hN x l
    exact propext (and_congr_right fun _ => ⟨fun k => r k a,fun k =>
      le_of_not_gt fun t => b (r (Nat.succ_le_of_lt t) k)⟩)
  rw [measure_congr eq]

theorem weighted_charge (c : FinitePositiveEventCharge A) {b : RawStoneSpace A → ℝ≥0∞}
    (h : Measurable b) (pos : ∀ᵐ x ∂law c, b x ≠ 0) (fin : (∫⁻ x, b x ∂law c) ≠ ∞) :
    ∃ d : FinitePositiveEventCharge A, Change (law c) (law d) b := by
  let : IsFiniteMeasure ((law c).withDensity b) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]; exact fin.lt_top⟩
  let : ((law c).withDensity b).Regular := regular_ac (withDensity_absolutelyContinuous _ _)
  exact ⟨charge _,h,pos,(ae_lt_top h fin).mono fun _ hx => hx.ne,(law_charge _).symm⟩

theorem inv_affine (h : Change (law c) (law d) b) (i : A.events ⊆ B.events) :
    Family.Affine (Family.homeo h i).symm := by
  let T := Family.homeo h i
  have inv (x : Family d i) : (T.symm x).read =
      x.read.withDensity (b⁻¹ ∘ rawStoneRestrict A i) := by
    have e : (T (T.symm x)).read =
        (T.symm x).read.withDensity (b ∘ rawStoneRestrict A i) :=
      Family.reweight_read h i (T.symm x)
    rw [T.apply_symm_apply] at e
    rw [e,h.undo (rawStoneRestrict A i).continuous.measurable (T.symm x).marginal]
  intro a t _ x y z hz
  rw [Family.mix_iff] at hz ⊢
  change (T.symm z).read = a • (T.symm x).read + t • (T.symm y).read
  rw [inv,inv,inv,hz,withDensity_add_measure,← Measure.coe_nnreal_smul,
    ← Measure.coe_nnreal_smul,withDensity_smul_measure,withDensity_smul_measure,
    Measure.coe_nnreal_smul,Measure.coe_nnreal_smul]

theorem model (c : FinitePositiveEventCharge A) (i : A.events ⊆ B.events)
    (hw : IsCompact (rawExtensionBanachWeakBody c i)) :
    ∃ (N : RawStoneSpace A → ℕ) (d : FinitePositiveEventCharge A)
      (τ : FinitePositiveEventCharge B),
      IsRank c i N ∧ IsRank d i N ∧ Change (law c) (law d) (reciprocal N) ∧
      RawChargeExtends c i τ ∧
      (∀ σ, RawChargeExtends d i σ → ∀ E, σ.value E ≤ τ.value E) ∧
      (∃ T : Family c i ≃ₜ Family d i, Family.Affine T ∧ Family.Affine T.symm ∧
        ∀ x, (T x).read = x.read.withDensity (reciprocal N ∘ rawStoneRestrict A i)) := by
  obtain ⟨N,r,y,u⟩ := rank_bound c i hw
  have fin : (∫⁻ x, reciprocal N x ∂law c) ≠ ∞ := by
    have v : reciprocal N ≤ᵐ[law c] fun _ => 1 := r.2.1.mono fun x hx =>
      ENNReal.inv_le_one.mpr (by exact_mod_cast hx)
    exact ne_top_of_le_ne_top (by simp) (lintegral_mono_ae v)
  obtain ⟨d,h⟩ := weighted_charge c (reciprocal_measurable r.1)
    (Eventually.of_forall fun x => ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (N x))) fin
  let T := Family.homeo h i
  have e : ∀ x, (T x).read = x.read.withDensity (reciprocal N ∘ rawStoneRestrict A i) :=
    Family.reweight_read h i
  have pos : ∀ᵐ x ∂law d, 0 < N x := h.ac.ae_le r.2.1
  refine ⟨N,d,y.raw,r,⟨r.1,pos,fun j => (Family.homeo_rank h i _ _ _).mp (r.2.2 j)⟩,
    h,y.property,?_,T,Family.affine_homeo h i,inv_affine h i,e⟩
  intro σ ext E
  let z : Family d i := ⟨σ,ext⟩
  have w : z.read ≤ y.read := by
    rw [← T.apply_symm_apply z,e]
    exact u _
  rw [← law_hat,← law_hat]
  exact w _

theorem after_example_2 (c : FinitePositiveEventCharge A) (i : A.events ⊆ B.events)
    (hw : IsCompact (rawExtensionBanachWeakBody c i)) :
    ∃ (d : FinitePositiveEventCharge A) (τ : FinitePositiveEventCharge B),
      τ.value ⟨univ,B.univ_mem⟩ = c.value ⟨univ,A.univ_mem⟩ ∧
      (∀ σ, RawChargeExtends d i σ → ∀ E, σ.value E ≤ τ.value E) ∧
      ∃ T : Family c i ≃ₜ Family d i, Family.Affine T ∧ Family.Affine T.symm := by
  obtain ⟨_,d,τ,_,_,_,ext,q,T,f,g,_⟩ := model c i hw
  exact ⟨d,τ,ext ⟨univ,A.univ_mem⟩,q,T,f,g⟩
end Lipecki2015
