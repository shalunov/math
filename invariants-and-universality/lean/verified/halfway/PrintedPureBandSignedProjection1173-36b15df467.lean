import PrintedDalesPlebanekCompactDual

open Set Filter Function MeasureTheory Topology
open scoped ENNReal Topology

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section

section Projection
variable {X K : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

abbrev RawPureDual (X : Type*) [TopologicalSpace X] [CompactSpace X] := C(X,ℝ) →L[ℝ] ℝ

/-- A signed projection band in the actual compact dual. Positivity
both of the projector and its complement states the order-band
property, in addition to exact idempotence and fixed ℓ¹ range. -/
structure RawPureDualProjection (ν : K → Measure X)
    [∀ k, (ν k).Regular] [∀ k, IsFiniteMeasure (ν k)] where
  P : RawPureDual X →ₗ[ℝ] RawPureDual X
  idempotent : ∀ Λ, P (P Λ) = P Λ
  positive : ∀ Λ, CompactDualPositive Λ → CompactDualPositive (P Λ)
  complement_positive : ∀ Λ, CompactDualPositive Λ → CompactDualPositive (Λ - P Λ)
  contractive : ∀ Λ, ‖P Λ‖ ≤ ‖Λ‖
  fixed_iff : ∀ Λ, P Λ = Λ ↔ ∃ d : ∀ k,Lp ℝ 1 (ν k),
    Summable (fun k=>‖d k‖) ∧ compactDualBandAssembly ν d = Λ

variable (ν : K → Measure X) [∀ k, (ν k).Regular] [∀ k, IsFiniteMeasure (ν k)]

def rawPureCoordinateCut (s : Set K) (d : ∀ k,Lp ℝ 1 (ν k)) : ∀ k,Lp ℝ 1 (ν k) := by
  classical
  exact fun k=>if k∈s then d k else 0

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [BorelSpace X] [∀ k, (ν k).Regular] [∀ k, IsFiniteMeasure (ν k)] in
theorem rawPureCoordinateCut_summable (s : Set K) (d : ∀ k,Lp ℝ 1 (ν k))
    (hd : Summable (fun k=>‖d k‖)) : Summable (fun k=>‖rawPureCoordinateCut ν s d k‖) :=
  hd.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>by
    classical
    by_cases h : k∈s <;> simp [rawPureCoordinateCut,h])

theorem rawPureCoordinateCut_assembly (s : Set K) (d : ∀ k,Lp ℝ 1 (ν k)) :
    compactDualBandAssembly ν (rawPureCoordinateCut ν s d) =
      compactDualBandAssembly (fun k : s=>ν k.1) (fun k=>d k.1) := by
  classical
  unfold compactDualBandAssembly
  rw [tsum_subtype s (fun k=>compactRadonDensityIsometry (ν k) (d k))]
  exact tsum_congr fun k=>by by_cases h : k∈s <;> simp [rawPureCoordinateCut,h]

theorem rawPureDualProjection_of_saturated_subfamily
    (H : Pairwise (fun i j=>ν i ⟂ₘ ν j)) (S : CompactDualSaturatedBank ν)
    (s : Set K) : Nonempty (RawPureDualProjection (fun k : s=>ν k.1)) := by
  classical
  let d := compactDualBandCoordinates ν H S (K:=ℝ)
  have hd (Λ : RawPureDual X) : Summable (fun k=>‖d Λ k‖) :=
    (compactDualBandCoordinates_spec ν H S Λ).1
  have hD (Λ : RawPureDual X) : compactDualBandAssembly ν (d Λ)=Λ :=
    (compactDualBandCoordinates_spec ν H S Λ).2
  let cut := rawPureCoordinateCut ν s
  let cCut := rawPureCoordinateCut ν sᶜ
  have hc (Λ : RawPureDual X) : Summable (fun k=>‖cut (d Λ) k‖) :=
    rawPureCoordinateCut_summable ν s (d Λ) (hd Λ)
  have hcc (Λ : RawPureDual X) : Summable (fun k=>‖cCut (d Λ) k‖) :=
    rawPureCoordinateCut_summable ν sᶜ (d Λ) (hd Λ)
  let P : RawPureDual X →ₗ[ℝ] RawPureDual X :=
    { toFun := fun Λ=>compactDualBandAssembly ν (cut (d Λ))
      map_add' := by
        intro Λ Γ
        have h : cut (d (Λ+Γ)) = cut (d Λ) + cut (d Γ) := by
          funext k
          change cut (compactDualBandCoordinates ν H S (Λ+Γ)) k = _
          rw [compactDualBandCoordinates_add]
          by_cases hk : k∈s <;> simp [cut,rawPureCoordinateCut,hk,d]
        rw [h,compactDualBandAssembly_add ν _ _ (hc Λ) (hc Γ)]
      map_smul' := by
        intro a Λ
        have h : cut (d (a • Λ)) = a • cut (d Λ) := by
          funext k
          change cut (compactDualBandCoordinates ν H S (a • Λ)) k = _
          rw [compactDualBandCoordinates_smul]
          by_cases hk : k∈s <;> simp [cut,rawPureCoordinateCut,hk,d]
        rw [h,compactDualBandAssembly_smul]
        rfl }
  have hCoord (Λ : RawPureDual X) : d (P Λ) = cut (d Λ) :=
    compactDualBandAssembly_injective ν H _ _ (hd _) (hc Λ) (hD (P Λ))
  have hI : ∀ Λ, P (P Λ) = P Λ := by
    intro Λ
    change compactDualBandAssembly ν (cut (d (P Λ))) = compactDualBandAssembly ν (cut (d Λ))
    rw [hCoord]
    congr 1
    funext k
    by_cases hk : k∈s <;> simp [cut,rawPureCoordinateCut,hk,d]
  have hP : ∀ Λ, CompactDualPositive Λ → CompactDualPositive (P Λ) := by
    intro Λ hΛ
    have hpos : CompactDualPositive (compactDualBandAssembly ν (d Λ)) := by rw [hD]; exact hΛ
    have hp := (compactDualBandAssembly_positive_iff ν H S (d Λ) (hd Λ)).mp hpos
    apply (compactDualBandAssembly_positive_iff ν H S (cut (d Λ)) (hc Λ)).mpr
    intro k
    by_cases hk : k∈s <;> simp [cut,rawPureCoordinateCut,hk,hp]
  have hQ : ∀ Λ, CompactDualPositive Λ → CompactDualPositive (Λ-P Λ) := by
    intro Λ hΛ
    have hpos : CompactDualPositive (compactDualBandAssembly ν (d Λ)) := by rw [hD]; exact hΛ
    have hp := (compactDualBandAssembly_positive_iff ν H S (d Λ) (hd Λ)).mp hpos
    have hadd : cut (d Λ) + cCut (d Λ) = d Λ := by
      funext k
      by_cases hk : k∈s <;> simp [cut,cCut,rawPureCoordinateCut,hk]
    have hz := compactDualBandAssembly_add ν _ _ (hc Λ) (hcc Λ)
    rw [hadd,hD] at hz
    have he : Λ - P Λ = compactDualBandAssembly ν (cCut (d Λ)) :=
      sub_eq_of_eq_add (hz.trans (add_comm _ _))
    rw [he]
    apply (compactDualBandAssembly_positive_iff ν H S (cCut (d Λ)) (hcc Λ)).mpr
    intro k
    by_cases hk : k∈s <;> simp [cCut,rawPureCoordinateCut,hk,hp]
  have hN : ∀ Λ, ‖P Λ‖ ≤ ‖Λ‖ := by
    intro Λ
    calc
      ‖P Λ‖ = ∑' k, ‖cut (d Λ) k‖ := compactDualBandAssembly_norm ν H _ (hc Λ)
      _ ≤ ∑' k, ‖d Λ k‖ := Summable.tsum_le_tsum
        (fun k=>by by_cases hk : k∈s <;> simp [cut,rawPureCoordinateCut,hk]) (hc Λ) (hd Λ)
      _ = ‖Λ‖ := (compactDualBandAssembly_norm ν H _ (hd Λ)).symm.trans (congrArg norm (hD Λ))
  refine ⟨⟨P,hI,hP,hQ,hN,fun Λ=>?_⟩⟩
  constructor
  · intro hf
    refine ⟨fun k=>d Λ k.1,(hd Λ).comp_injective Subtype.val_injective,?_⟩
    exact (rawPureCoordinateCut_assembly ν s (d Λ)).symm.trans hf
  · rintro ⟨w,hw,hwΛ⟩
    let z (k : K) : Lp ℝ 1 (ν k) := if h : k∈s then w ⟨k,h⟩ else 0
    have he (k : s) : z k.1 = w k := by
      simp only [z,dite_eq_left k.2]
    have hz : Summable (fun k=>‖z k‖) := by
      have hSub : Summable (fun k : s=>‖z k.1‖) := by simpa only [he] using hw
      have hi := (summable_subtype_iff_indicator (s:=s) (f:=fun k=>‖z k‖)).mp hSub
      exact hi.congr (fun k=>by by_cases hk : k∈s <;> simp [z,hk])
    have hcEq : cut z = z := by
      funext k
      by_cases hk : k∈s <;> simp [z,cut,rawPureCoordinateCut,hk]
    have hwEq : compactDualBandAssembly ν z=Λ := by
      rw [←hcEq,rawPureCoordinateCut_assembly,show (fun k : s=>z k.1)=w from funext he]
      exact hwΛ
    have hdEq : d Λ = z :=
      compactDualBandAssembly_injective ν H _ _ (hd Λ) hz ((hD Λ).trans hwEq.symm)
    change compactDualBandAssembly ν (cut (d Λ)) = Λ
    rw [hdEq,hcEq,hwEq]

#print axioms rawPureDualProjection_of_saturated_subfamily

variable {J : Type*}

theorem RawPureDualProjection.reindex
    (P : RawPureDualProjection ν) (e : J ≃ K) :
    Nonempty (RawPureDualProjection (fun j => ν (e j))) := by
  refine ⟨⟨P.P,P.idempotent,P.positive,P.complement_positive,P.contractive,fun Λ=>?_⟩⟩
  constructor
  · intro h
    obtain ⟨d,hd,hΛ⟩ := (P.fixed_iff Λ).mp h
    refine ⟨fun j=>d (e j),hd.comp_injective e.injective,?_⟩
    exact (e.tsum_eq (fun k=>compactRadonDensityIsometry (ν k) (d k))).trans hΛ
  · rintro ⟨d,hd,hΛ⟩
    let w := Equiv.piCongrLeft (fun k=>Lp ℝ 1 (ν k)) e d
    have he (j : J) : w (e j) = d j := Equiv.piCongrLeft_apply_apply _ _ _ _
    have hw : Summable (fun k=>‖w k‖) := by
      apply e.summable_iff.mp
      exact hd.congr (fun j=>(congrArg norm (he j)).symm)
    apply (P.fixed_iff Λ).mpr
    refine ⟨w,hw,?_⟩
    calc
      compactDualBandAssembly ν w =
          ∑' j, compactRadonDensityIsometry (ν (e j)) (w (e j)) :=
        (e.tsum_eq (fun k=>compactRadonDensityIsometry (ν k) (w k))).symm
      _ = compactDualBandAssembly (fun j=>ν (e j)) d := tsum_congr fun j=>by rw [he]
      _ = Λ := hΛ

omit [T2Space X] [CompactSpace X] [BorelSpace X] in
/-- Extend a prescribed nonsingular, pairwise singular Radon bank
to a saturated one. Maximization is among whole measures, not a
global partition into measurable carriers. -/
theorem exists_rawPureDualSaturatedSuperbank
    (H : Pairwise (fun i j=>ν i ⟂ₘ ν j)) (hN : ∀ k,ν k ≠ 0) :
    ∃ A : Set (Measure X), (∀ k,ν k∈A) ∧
      (∀ μ ∈ A, IsFiniteMeasure μ ∧ μ.Regular ∧ μ≠0) ∧
      A.Pairwise (fun a b=>a ⟂ₘ b) ∧ CompactDualSaturatedBank (fun a : A=>a.1) := by
  classical
  let C : Set (Set (Measure X)) :=
    {A | (∀ μ ∈ A, IsFiniteMeasure μ ∧ μ.Regular ∧ μ≠0) ∧ A.Pairwise (fun a b=>a ⟂ₘ b)}
  have hR : range ν ∈ C := by
    refine ⟨?_,?_⟩
    · rintro _ ⟨k,rfl⟩
      exact ⟨inferInstance,inferInstance,hN k⟩
    · rintro a ⟨i,rfl⟩ b ⟨j,rfl⟩ hab
      exact H (fun h=>hab (congrArg ν h))
  have hChains (C' : Set (Set (Measure X))) (hC' : C' ⊆ C)
      (hChain : IsChain (· ⊆ ·) C') (_ : C'.Nonempty) :
      ∃ s ∈ C, ∀ u ∈ C', u ⊆ s := by
    refine ⟨⋃₀ C',⟨?_,?_⟩,fun s hs=>subset_sUnion_of_mem hs⟩
    · rintro μ ⟨D,hD,hμ⟩
      exact (hC' hD).1 μ hμ
    · rintro μ ⟨D,hD,hμ⟩ ρ ⟨E,hE,hρ⟩ hNe
      rcases hChain.total hD hE with h | h
      · exact (hC' hE).2 (h hμ) hρ hNe
      · exact (hC' hD).2 hμ (h hρ) hNe
  obtain ⟨A,hA,hMax⟩ := zorn_subset_nonempty C hChains (range ν) hR
  refine ⟨A,fun k=>hA (mem_range_self k),hMax.prop.1,hMax.prop.2,?_⟩
  intro μ hμ hRμ hNe
  by_contra! hAway
  have hi : insert μ A ∈ C := by
    refine ⟨?_,?_⟩
    · intro v hv
      rcases mem_insert_iff.mp hv with rfl | hv
      · exact ⟨hμ,hRμ,hNe⟩
      · exact hMax.prop.1 v hv
    · intro a ha b hb hab
      rcases mem_insert_iff.mp ha with hAeq | haA <;> rcases mem_insert_iff.mp hb with hBeq | hbA
      · exact (hab (hAeq.trans hBeq.symm)).elim
      · rw [hAeq]
        exact hAway ⟨b,hbA⟩
      · rw [hBeq]
        exact (hAway ⟨a,haA⟩).symm
      · exact hMax.prop.2 haA hbA hab
  have hIncl := (maximal_subset_iff'.mp hMax).2 hi (subset_insert μ A)
  have hself := hAway ⟨μ,hIncl (mem_insert μ A)⟩
  exact hNe (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular .rfl hself)

/-- Arbitrary prescribed pairwise singular nonzero Radon rows have
one signed order projection onto exactly their norm-summable
coordinate sums. -/
theorem rawPureDualProjection_of_pairwise_singular
    (H : Pairwise (fun i j=>ν i ⟂ₘ ν j)) (hN : ∀ k,ν k ≠ 0) :
    Nonempty (RawPureDualProjection ν) := by
  classical
  obtain ⟨A,hA,hReg,hPair,hSat⟩ := exists_rawPureDualSaturatedSuperbank ν H hN
  let v (a : A) := a.1
  let : ∀ a : A, IsFiniteMeasure (v a) := fun a=>(hReg a.1 a.2).1
  let : ∀ a : A, (v a).Regular := fun a=>(hReg a.1 a.2).2.1
  let e (k : K) : A := ⟨ν k,hA k⟩
  have he : Injective e := by
    intro i j h
    by_contra hNe
    have hs := H hNe
    have hEq : ν i=ν j := congrArg (fun a : A=>a.1) h
    change ν i ⟂ₘ ν j at hs
    rw [←hEq] at hs
    exact hN i (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular .rfl hs)
  let s := range e
  let f : K ≃ s := Equiv.ofInjective e he
  have hS : Pairwise (fun a b : A=>v a ⟂ₘ v b) := fun a b h=>hPair a.2 b.2 (fun e=>h (Subtype.ext e))
  obtain ⟨P⟩ := rawPureDualProjection_of_saturated_subfamily v hS hSat s
  exact P.reindex _ f

#print axioms rawPureDualProjection_of_pairwise_singular

end Projection
end
end InvariantsAndUniversality.MeasureGeometry
