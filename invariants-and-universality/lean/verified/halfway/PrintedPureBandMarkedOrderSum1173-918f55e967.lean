import PrintedPureBandSignedProjection1173
import PrintedPureBandAmbientRow1173

open Set Filter Function MeasureTheory Topology
open scoped ENNReal Topology

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section

section OrderedSum
variable {I X B : Type*} {Y : I → Type*}
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [∀ i, MeasurableSpace (Y i)]
variable (ν : I → Measure X) (β : ∀ i,Measure (Y i))
variable [∀ i, (ν i).Regular] [∀ i, IsFiniteMeasure (ν i)]

theorem rawPureAssembly_positive_iff
    (H : Pairwise (fun i j=>ν i ⟂ₘ ν j)) (hN : ∀ i,ν i≠0)
    (d : ∀ i,Lp ℝ 1 (ν i)) (hd : Summable (fun i=>‖d i‖)) :
    CompactDualPositive (compactDualBandAssembly ν d) ↔ ∀ i,0 ≤ d i := by
  classical
  obtain ⟨A,hA,hReg,hPair,hSat⟩ := exists_rawPureDualSaturatedSuperbank ν H hN
  let v (a : A) := a.1
  let _ : ∀ a : A,IsFiniteMeasure (v a) := fun a=>(hReg a.1 a.2).1
  let _ : ∀ a : A,(v a).Regular := fun a=>(hReg a.1 a.2).2.1
  let e (i : I) : A := ⟨ν i,hA i⟩
  have he : Injective e := by
    intro i j h
    by_contra hNe
    have hs := H hNe
    have hEq : ν i=ν j := congrArg (fun a : A=>a.1) h
    change ν i ⟂ₘ ν j at hs
    rw [←hEq] at hs
    exact hN i (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular .rfl hs)
  let S := range e
  let f : I ≃ S := Equiv.ofInjective e he
  let d' (i : I) : Lp ℝ 1 (v (f i).1) := d i
  let w : ∀ j : S,Lp ℝ 1 (v j.1) := Equiv.piCongrLeft
    (fun j : S=>Lp ℝ 1 (v j.1)) f d'
  have hwe (i : I) : w (f i) = d i :=
    Equiv.piCongrLeft_apply_apply (fun j : S=>Lp ℝ 1 (v j.1)) f d' i
  have hw : Summable (fun j=>‖w j‖) := f.summable_iff.mp
    (hd.congr fun i=>(congrArg norm (hwe i)).symm)
  let z (a : A) : Lp ℝ 1 (v a) := if h : a∈S then w ⟨a,h⟩ else 0
  have hz (j : S) : z j.1 = w j := by simp only [z,dite_eq_left j.2]
  have hz' : Summable (fun a=>‖z a‖) := by
    have ht : Summable (fun j : S=>‖z j.1‖) := by simpa only [hz] using hw
    have h := (summable_subtype_iff_indicator (s:=S) (f:=fun a=>‖z a‖)).mp ht
    exact h.congr (fun a=>by by_cases ha : a∈S <;> simp [z,ha])
  have hCut : rawPureCoordinateCut v S z=z := by
    funext a
    by_cases ha : a∈S <;> simp [z,rawPureCoordinateCut,ha]
  have hEq : compactDualBandAssembly v z=compactDualBandAssembly ν d := by
    rw [←hCut,rawPureCoordinateCut_assembly,show (fun j : S=>z j.1)=w from funext hz]
    change (∑' j : S,compactRadonDensityIsometry (v j.1) (w j)) =
      ∑' i,compactRadonDensityIsometry (ν i) (d i)
    rw [←f.tsum_eq]
    exact tsum_congr fun i=>by
      change compactRadonDensityIsometry (ν i) (w (f i)) =
        compactRadonDensityIsometry (ν i) (d i)
      rw [hwe]
  rw [←hEq,compactDualBandAssembly_positive_iff v
    (fun a b h=>hPair a.2 b.2 (fun q=>h (Subtype.ext q))) hSat _ hz']
  constructor
  · intro hp i
    have hp' : (0 : Lp ℝ 1 (ν i)) ≤ z (e i) := hp (e i)
    rw [show z (e i)=w (f i) from hz (f i),hwe i] at hp'
    exact hp'
  · intro hp a
    by_cases ha : a∈S
    · have hwa := hp (f.symm ⟨a,ha⟩)
      have hwz : 0≤w ⟨a,ha⟩ := by
        rw [←f.apply_symm_apply ⟨a,ha⟩,hwe]
        exact hwa
      simpa only [z,dite_eq_left ha] using hwz
    · simp [z,ha]

/-- The dependent ℓ¹ direct sum, with its precise nonnegative real
summability predicate; its norm in the result is the sum of norms. -/
def RawPureL1Sum : Submodule ℝ (∀ i,Lp ℝ 1 (β i)) where
  carrier := {d | Summable (fun i=>‖d i‖)}
  zero_mem' := by simp
  add_mem' {d e} hd he := by
    change Summable (fun i=>‖d i‖) at hd
    change Summable (fun i=>‖e i‖) at he
    exact (hd.add he).of_nonneg_of_le (fun _=>norm_nonneg _) (fun i=>norm_add_le (d i) (e i))
  smul_mem' a d hd := by
    change Summable (fun i=>‖d i‖) at hd
    change Summable (fun i=>‖a • d i‖)
    simp only [norm_smul]
    exact hd.mul_left ‖a‖

def rawPureClopenIndicator {C : Set X} (hC : IsClopen C) : C(X,ℝ) :=
  ⟨C.indicator (fun _=>1),hC.continuous_indicator continuous_const⟩

/-- Every signed base clopen is read from the sum of its physical
components. The base event is arbitrary in the original σ-algebra:
original events are exactly the clopens of its base Stone space. -/
structure RawPureMarkedProjection (p : X→B) (q : ∀ i,Y i→B) (hp : Continuous p) where
  project : RawPureDualProjection ν
  realize : RawPureL1Sum β →ₗ[ℝ] RawPureDual X
  assembly : ∀ d, ∃ a : ∀ i,Lp ℝ 1 (ν i), Summable (fun i=>‖a i‖) ∧
    realize d=compactDualBandAssembly ν a
  norm_exact : ∀ d : RawPureL1Sum β, ‖realize d‖=∑' i,‖d.1 i‖
  cone_exact : ∀ d : RawPureL1Sum β, CompactDualPositive (realize d) ↔ ∀ i,0≤d.1 i
  range_exact : ∀ Λ, project.P Λ=Λ ↔ ∃ d,realize d=Λ
  base_exact : ∀ (d : RawPureL1Sum β) (C : Set B) (hC : IsClopen C),
    realize d (rawPureClopenIndicator (hC.preimage hp)) =
      ∑' i, ∫ y in q i ⁻¹' C, d.1 i y ∂β i

set_option maxHeartbeats 800000 in
theorem rawPureMarkedProjection_of_rows
    (p : X→B) (q : ∀ i,Y i→B) (hp : Continuous p)
    (H : Pairwise (fun i j=>ν i ⟂ₘ ν j)) (hN : ∀ i,ν i≠0)
    (e : ∀ i,RawPureMarkedL1 (ν i) (β i) p (q i)) :
    Nonempty (RawPureMarkedProjection ν β p q hp) := by
  obtain ⟨P⟩ := rawPureDualProjection_of_pairwise_singular ν H hN
  let a (d : RawPureL1Sum β) (i : I) := (e i).equiv (d.1 i)
  have ha (d : RawPureL1Sum β) : Summable (fun i=>‖a d i‖) := by
    simpa only [a,(e _).equiv.norm_map] using
      (show Summable (fun i=>‖d.1 i‖) from d.2)
  let L : RawPureL1Sum β →ₗ[ℝ] RawPureDual X :=
    { toFun := fun d=>compactDualBandAssembly ν (a d)
      map_add' := fun d e' => (congrArg (compactDualBandAssembly ν)
        (funext fun i=>map_add (e i).equiv _ _)).trans (compactDualBandAssembly_add ν _ _ (ha d) (ha e'))
      map_smul' := fun c d =>
        (congrArg (compactDualBandAssembly ν) (funext fun i=>map_smul (e i).equiv c _)).trans
          (compactDualBandAssembly_smul ν _ _) }
  refine ⟨⟨P,L,fun d=>⟨a d,ha d,rfl⟩,?_,?_,?_,?_⟩⟩
  · intro d
    change ‖compactDualBandAssembly ν (a d)‖=_
    rw [compactDualBandAssembly_norm ν H _ (ha d)]
    exact tsum_congr fun i=>(e i).equiv.norm_map _
  · intro d
    change CompactDualPositive (compactDualBandAssembly ν (a d)) ↔ _
    rw [rawPureAssembly_positive_iff ν H hN _ (ha d)]
    exact forall_congr' fun i=>(e i).positive _
  · intro Λ
    rw [P.fixed_iff]
    constructor
    · rintro ⟨w,hw,hwΛ⟩
      let d (i : I) := (e i).equiv.symm (w i)
      have hd : Summable (fun i=>‖d i‖) := hw.congr fun i=>((e i).equiv.symm.norm_map _).symm
      refine ⟨⟨d,hd⟩,?_⟩
      change compactDualBandAssembly ν (fun i=>(e i).equiv ((e i).equiv.symm (w i)))=Λ
      simpa only [LinearIsometryEquiv.apply_symm_apply] using hwΛ
    · rintro ⟨d,hd⟩
      exact ⟨a d,ha d,hd⟩
  · intro d C hC
    let g := rawPureClopenIndicator (hC.preimage hp)
    have heq (i : I) : compactRadonDensityIsometry (ν i) (a d i) g =
        ∫ y in q i ⁻¹' C, d.1 i y ∂β i := by
      change (∫ x,a d i x * g x∂ν i) = _
      rw [show (fun x=>a d i x*g x)=(p ⁻¹' C).indicator (fun x=>a d i x) by
        funext x
        by_cases hx : p x∈C
        · simp [g,rawPureClopenIndicator,hx]
        · simp [g,rawPureClopenIndicator,hx]]
      rw [integral_indicator (hC.preimage hp).2.measurableSet]
      exact (e i).mark (d.1 i) C hC.2.measurableSet
    have hs := (ContinuousLinearMap.apply ℝ ℝ g).hasSum
      (compactDualBandAssembly_summable ν (a d) (ha d)).hasSum
    change (ContinuousLinearMap.apply ℝ ℝ g) (compactDualBandAssembly ν (a d)) = _
    unfold compactDualBandAssembly
    rw [←hs.tsum_eq]
    exact tsum_congr heq

#print axioms rawPureAssembly_positive_iff
#print axioms rawPureMarkedProjection_of_rows
end OrderedSum
end
end InvariantsAndUniversality.MeasureGeometry
