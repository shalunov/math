
module
public import AdditionalMomentConstraints
import all AdditionalMomentConstraints
public import PurificationSequences
import all PurificationGeometry
import all PurificationSequences
public section
open MeasureTheory Set Filter Function Topology
open InvariantsAndUniversality.MeasureExtensions InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators Topology
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000

section RelativeRanks
variable {S X V Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace V]
variable (P : Y→Measure S)
variable (p : S→X) (q : S→V) (t : V→X)
variable (μ : Measure X)
variable (hp : Measurable p) (hq : Measurable q) (ht : Measurable t) (hpt : p=t∘q)

/-- A literal base patch with finitely many pairwise singular partial
lifts of the same observation. All marginals and restrictions are physical. -/
def CommonObservationPatch (n : ℕ) (A : Set X) : Prop :=
  MeasurableSet A ∧ ∃ r : Fin n→Measure S,
    (∀ j, CountablyGeneratedAC P (r j)) ∧
    (∀ j, (r j).map p=μ.restrict A) ∧
    Pairwise (fun i j => r i ⟂ₘ r j) ∧
    (∀ i j, (r i).map q=(r j).map q)

theorem commonObservationPatch_empty (n : ℕ) :
    CommonObservationPatch P p q μ n ∅ := by
  refine ⟨MeasurableSet.empty,fun _ => 0,fun _ => CountablyGeneratedAC.zero P,
    fun _ => by simp,fun _ _ _ => Measure.MutuallySingular.zero_left,fun _ _ => rfl⟩

theorem commonObservationPatch_lower {m n : ℕ} (h : m≤n) {A : Set X}
    (hA : CommonObservationPatch P p q μ n A) :
    CommonObservationPatch P p q μ m A := by
  obtain ⟨hm,r,hB,hP,hS,hQ⟩ := hA
  refine ⟨hm,fun j => r (Fin.castLE h j),fun j => hB _,fun j => hP _,?_ ,fun i j => hQ _ _⟩
  exact fun i j hij => hS (fun he => hij (Fin.castLE_injective h he))

include hp hq ht hpt in
theorem commonObservationPatch_restrict {n : ℕ} {A B : Set X}
    (hA : CommonObservationPatch P p q μ n A) (hB : MeasurableSet B) (hSub : B⊆A) :
    CommonObservationPatch P p q μ n B := by
  obtain ⟨_,r,hM,hP,hS,hQ⟩ := hA
  let v (i : Fin n) := (r i).restrict (p ⁻¹' B)
  have hv (i : Fin n) : v i=(r i).restrict (q ⁻¹' (t ⁻¹' B)) := by
    change (r i).restrict (p ⁻¹' B)=_
    rw [hpt]
    rfl
  refine ⟨hB,v,fun i => (hM i).mono Measure.restrict_le_self,?_,
    fun i j hij => (hS hij).mono Measure.restrict_le_self Measure.restrict_le_self,?_⟩
  · intro j
    change ((r j).restrict (p ⁻¹' B)).map p=μ.restrict B
    rw [← Measure.restrict_map hp hB,hP j,Measure.restrict_restrict_of_subset hSub]
  · intro i j
    rw [hv i,hv j,← Measure.restrict_map hq (ht hB),← Measure.restrict_map hq (ht hB),hQ i j]

include hp hq ht hpt in
theorem commonObservationPatch_iUnion {n : ℕ} (A : ℕ→Set X)
    (hA : ∀ k, CommonObservationPatch P p q μ n (A k)) :
    CommonObservationPatch P p q μ n (⋃ k,A k) := by
  classical
  let D := disjointed A
  have hD (k : ℕ) : MeasurableSet (D k) := MeasurableSet.disjointed (fun k => (hA k).1) k
  have hCells (k : ℕ) : CommonObservationPatch P p q μ n (D k) :=
    commonObservationPatch_restrict P p q t μ hp hq ht hpt (hA k) (hD k) (disjointed_subset A k)
  choose w hW hM hS hQ using fun k => (hCells k).2
  let v (i : Fin n) := Measure.sum (fun k => w k i)
  refine ⟨MeasurableSet.iUnion (fun k => (hA k).1),v,fun i => CountablyGeneratedAC.sum (fun k => hW k i),?_ ,?_ ,?_⟩
  · intro i
    change (Measure.sum (fun k => w k i)).map p=_
    rw [Measure.map_sum hp.aemeasurable,show (fun k => (w k i).map p)=(fun k => μ.restrict (D k)) from
      funext (fun k => hM k i),← Measure.restrict_iUnion (disjoint_disjointed A) hD,iUnion_disjointed]
  · intro i j hij
    change Measure.sum (fun k => w k i) ⟂ₘ Measure.sum (fun k => w k j)
    rw [Measure.MutuallySingular.sum_left]
    intro k
    rw [Measure.MutuallySingular.sum_right]
    intro l
    by_cases he : k=l
    · subst l
      exact hS k hij
    · use p ⁻¹' (D k)ᶜ, hp (hD k).compl
      have hz (r s : ℕ) (z : Fin n) (hh : Disjoint (D r) (D s)) :
          w s z (p ⁻¹' D r)=0 := by
        rw [← Measure.map_apply hp (hD r),hM s z,Measure.restrict_apply (hD r),
          disjoint_iff_inter_eq_empty.mp hh,measure_empty]
      refine ⟨?_,?_⟩
      · rw [← Measure.map_apply hp (hD k).compl,hM k i,Measure.restrict_apply (hD k).compl,
          compl_inter_self,measure_empty]
      · simpa only [← preimage_compl,compl_compl] using hz k l j (disjoint_disjointed A he)
  · intro i j
    change (Measure.sum fun k => w k i).map q=(Measure.sum fun k => w k j).map q
    rw [Measure.map_sum hq.aemeasurable,Measure.map_sum hq.aemeasurable]
    exact congrArg Measure.sum (funext (fun k => hQ k i j))

include hp hq ht hpt in
theorem largest_common_observation_patch [IsFiniteMeasure μ] (n : ℕ) :
    ∃ U, CommonObservationPatch P p q μ n U ∧
      ∀ A, CommonObservationPatch P p q μ n A → μ (A\U)=0 := by
  classical
  let I := {A : Set X // CommonObservationPatch P p q μ n A}
  obtain ⟨J,hJ,hCover⟩ := finiteMeasure_countable_essential_cover μ
    (fun A : I => A.1) (fun A => A.2.1)
  obtain ⟨b,hb⟩ := countable_subset_sequence_cover hJ (⟨∅,commonObservationPatch_empty P p q μ n⟩ : I)
  let U := ⋃ k : ℕ, (b k).1
  refine ⟨U,commonObservationPatch_iUnion P p q t μ hp hq ht hpt _ (fun k => (b k).2),?_⟩
  intro A hA
  apply measure_mono_null _ (hCover ⟨A,hA⟩)
  apply sdiff_subset_sdiff_right
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨k,hk⟩ := hb i.2
  exact mem_iUnion.mpr ⟨k,hk.symm ▸ hi⟩

#print axioms commonObservationPatch_iUnion
#print axioms largest_common_observation_patch
end RelativeRanks

section RelativeNormalization
variable {S X V Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace V]
variable {P : Y→Measure S}
variable {p : S→X} {q : S→V} {t : V→X}
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hp : Measurable p) (hq : Measurable q) (ht : Measurable t) (hpt : p=t∘q)

theorem countablyGeneratedAC_of_absCont {a b : Measure S}
    (hb : CountablyGeneratedAC P b) (hab : a≪b) : CountablyGeneratedAC P a := by
  obtain ⟨J,hJ,hAC⟩ := hb
  exact ⟨J,hJ,hab.trans hAC⟩

theorem observationSubLift {R : Type*} [MeasurableSpace R]
    {q : S→R} (hq : Measurable q) (ρ : Measure S) [IsFiniteMeasure ρ]
    (ν : Measure R) (hν : ν≤ρ.map q) :
    ∃ u : Measure S, u≤ρ ∧ u.map q=ν := by
  letI : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hν
  let d := ν.rnDeriv (ρ.map q)
  let u := ρ.withDensity (d∘q)
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have hD : ∀ᵐ x ∂ρ.map q, d x≤1 := Measure.rnDeriv_le_one_of_le hν
  have hA : ∀ᵐ s ∂ρ, d (q s)≤1 := ae_of_ae_map hq.aemeasurable hD
  have h₁ : u≤ρ.withDensity 1 := withDensity_mono hA
  refine ⟨u,h₁.trans_eq withDensity_one,?_⟩
  change (ρ.withDensity (d∘q)).map q=ν
  rw [density_map_comp hq _ hd,Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hν)]

include hp hq ht hpt in
/-- Exact vertical-rank normalization: singular lifts of one
observation with a smaller absolutely continuous base marginal become
partial lifts of the unweighted base on its actual positive-density patch. -/
theorem normalized_common_observation_patch {n : ℕ}
    (r : Fin (n+1)→Measure S) [∀ i, IsFiniteMeasure (r i)]
    (hR : ∀ i,CountablyGeneratedAC P (r i))
    (hS : Pairwise (fun i j => r i ⟂ₘ r j))
    (ν : Measure V) (hObs : ∀ i,(r i).map q=ν)
    (hMarg : ν.map t≤μ) :
    CommonObservationPatch P p q μ (n+1) (originalCellDensitySupport p (r 0) μ) := by
  let A := originalCellDensitySupport p (r 0) μ
  have hMap (i : Fin (n+1)) : (r i).map p=ν.map t := by
    rw [hpt,← Measure.map_map ht hq,hObs]
  have hA : MeasurableSet A := originalCellDensitySupport_measurable (r 0) μ
  have hEq (i : Fin (n+1)) : originalCellDensitySupport p (r i) μ=A := by
    unfold A originalCellDensitySupport
    rw [hMap,hMap]
  let u (i : Fin (n+1)) := originalCellNormalize p (r i) μ A
  have hu (i : Fin (n+1)) : u i≪r i := by
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
      (withDensity_absolutelyContinuous _ _)
  refine ⟨hA,u,fun i => countablyGeneratedAC_of_absCont (hR i) (hu i),?_,
    fun i j hij => (hS hij).mono_ac (hu i) (hu j),?_⟩
  · intro i
    exact originalCellNormalize_map hp _ _ ((hMap i).trans_le hMarg) hA
      (by rw [hEq,sdiff_self,measure_empty])
  · intro i j
    let d := (ν.map t).rnDeriv μ
    have hd : Measurable (d⁻¹∘t) := (Measure.measurable_rnDeriv _ _).inv.comp ht
    have he (k : Fin (n+1)) : (u k).map q=(ν.withDensity (d⁻¹∘t)).restrict (t ⁻¹' A) := by
      unfold u originalCellNormalize
      rw [hMap,hpt]
      change (((r k).withDensity ((d⁻¹∘t)∘q)).restrict (q ⁻¹' (t ⁻¹' A))).map q=_
      rw [← Measure.restrict_map hq (ht hA),density_map_comp hq _ hd,hObs]
    exact (he i).trans (he j).symm

include hp hq ht hpt in
theorem observation_loss_outside_two_patch {U : Set X}
    (_hU : MeasurableSet U)
    (hGreat : ∀ A, CommonObservationPatch P p q μ 2 A → μ (A\U)=0)
    (ρ σ : Measure S) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hρ : CountablyGeneratedAC P ρ) (hσ : CountablyGeneratedAC P σ)
    (hpρ : ρ.map p≤μ.restrict Uᶜ) (_hpσ : σ.map p≤μ.restrict Uᶜ) (hSing : ρ ⟂ₘ σ) :
    ρ.map q ⟂ₘ σ.map q := by
  let ν := ρ.map q ⊓ σ.map q
  rw [Measure.mutuallySingular_iff_disjoint,disjoint_iff]
  by_contra hν
  obtain ⟨r,hr,hqr⟩ := observationSubLift hq ρ ν inf_le_left
  obtain ⟨s,hs,hqs⟩ := observationSubLift hq σ ν inf_le_right
  let v : Fin 2→Measure S := Fin.cases r (fun _ => s)
  letI (k : Fin 2) : IsFiniteMeasure (v k) := Fin.cases
    (isFiniteMeasure_of_le _ hr) (fun _ => isFiniteMeasure_of_le _ hs) k
  have hR (k : Fin 2) : CountablyGeneratedAC P (v k) :=
    Fin.cases (hρ.mono hr) (fun _ => hσ.mono hs) k
  have hV (k : Fin 2) : (v k).map q=ν := Fin.cases hqr (fun _ => hqs) k
  have hD : Pairwise (fun i j => v i ⟂ₘ v j) := by
    intro i j hij
    have ha := hSing.mono hr hs
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ha
    · exact ha.symm
    · exact (hij rfl).elim
  have hM : ν.map t≤μ.restrict Uᶜ := by
    rw [← hqr,Measure.map_map ht hq,← hpt]
    exact (Measure.map_mono hr hp).trans hpρ
  let A := originalCellDensitySupport p (v 0) μ
  have hP := normalized_common_observation_patch hp hq ht hpt (μ:=μ) (n:=1)
    v hR hD ν hV (hM.trans Measure.restrict_le_self)
  have hU' : μ (A\U)=0 := hGreat A hP
  have hBase : (v 0).map p = ν.map t := by rw [hpt,← Measure.map_map ht hq,hV]
  have hOn : (ν.map t) Aᶜ=0 := by
    have he := originalCellDensitySupport_carries (p:=p) (v 0) μ (hBase.trans_le
      (hM.trans Measure.restrict_le_self))
    rwa [hBase] at he
  have hZ : (ν.map t) A=0 := by
    apply nonpos_iff_eq_zero.mp
    exact (hM A).trans_eq (by rw [Measure.restrict_apply hP.1,← Set.sdiff_eq,hU'])
  apply hν
  apply Measure.measure_univ_eq_zero.mp
  have hTot := measure_add_measure_compl (μ:=ν.map t) hP.1
  rw [hZ,hOn,zero_add,Measure.map_apply ht MeasurableSet.univ,preimage_univ] at hTot
  exact hTot.symm

#print axioms observationSubLift
#print axioms normalized_common_observation_patch
#print axioms observation_loss_outside_two_patch
end RelativeNormalization

section PairRecovery
variable {S X V Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace V]

theorem common_part_add_meet_of_singular (κ a b : Measure S)
    (h : a ⟂ₘ b) : (κ+a)⊓(κ+b)=κ := by
  let T := h.nullSet
  have hT : MeasurableSet T := h.measurableSet_nullSet
  have h₁ : ((κ+a)⊓(κ+b)).restrict T=κ.restrict T := by
    rw [finite_measure_restrict_meet _ _ hT,Measure.restrict_add,Measure.restrict_add,
      show a.restrict T=0 from h.restrict_nullSet,add_zero]
    exact inf_eq_left.mpr (Measure.le_add_right le_rfl)
  have h₂ : ((κ+a)⊓(κ+b)).restrict Tᶜ=κ.restrict Tᶜ := by
    rw [finite_measure_restrict_meet _ _ hT.compl,Measure.restrict_add,Measure.restrict_add,
      show b.restrict Tᶜ=0 from h.restrict_compl_nullSet,add_zero]
    exact inf_eq_right.mpr (Measure.le_add_right le_rfl)
  calc
    _ = ((κ+a)⊓(κ+b)).restrict T+((κ+a)⊓(κ+b)).restrict Tᶜ :=
      (Measure.restrict_add_restrict_compl hT).symm
    _ = κ := by rw [h₁,h₂,Measure.restrict_add_restrict_compl hT]

theorem finite_measures_common_plus_singular (ρ σ : Measure S) [IsFiniteMeasure ρ] [IsFiniteMeasure σ] :
    ∃ a b : Measure S,
    ρ = (ρ⊓σ)+a ∧ σ = (ρ⊓σ)+b ∧ a ⟂ₘ b := by
  obtain ⟨T,hT⟩ := exists_isHahnDecomposition ρ σ
  let a := ρ.restrict Tᶜ-σ.restrict Tᶜ
  let b := σ.restrict T-ρ.restrict T
  let κ := ρ.restrict T+σ.restrict Tᶜ
  have hA : a+σ.restrict Tᶜ=ρ.restrict Tᶜ := Measure.sub_add_cancel_of_le hT.ge_on_compl
  have hB : b+ρ.restrict T=σ.restrict T := Measure.sub_add_cancel_of_le hT.le_on
  have h₁ : ρ=κ+a := by
    unfold κ
    rw [add_assoc,add_comm (σ.restrict Tᶜ) a,hA,Measure.restrict_add_restrict_compl hT.measurableSet]
  have h₂ : σ=κ+b := by
    unfold κ
    rw [add_right_comm,add_comm (ρ.restrict T) b,hB,Measure.restrict_add_restrict_compl hT.measurableSet]
  have hS : a ⟂ₘ b := by
    refine ⟨T,hT.measurableSet,measure_mono_null (subset_refl T) ?_,?_⟩
    · have h : a≤ρ.restrict Tᶜ := Measure.sub_le
      exact nonpos_iff_eq_zero.mp ((h T).trans_eq (by
        rw [Measure.restrict_apply hT.measurableSet,inter_compl_self,measure_empty]))
    · have h : b≤σ.restrict T := Measure.sub_le
      exact nonpos_iff_eq_zero.mp ((h Tᶜ).trans_eq (by
        rw [Measure.restrict_apply hT.measurableSet.compl,compl_inter_self,measure_empty]))
  have he : ρ⊓σ=κ :=
    (congrArg₂ (·⊓·) h₁ h₂).trans (common_part_add_meet_of_singular κ a b hS)
  exact ⟨a,b,he.symm ▸ h₁,he.symm ▸ h₂,hS⟩

variable {P : Y→Measure S}
variable {p : S→X} {q : S→V} {t : V→X}
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hp : Measurable p) (hq : Measurable q) (ht : Measurable t) (hpt : p=t∘q)

include hp hq ht hpt in
theorem observation_meet_outside_two_patch {U : Set X} (hU : MeasurableSet U)
    (hGreat : ∀ A, CommonObservationPatch P p q μ 2 A → μ (A\U)=0)
    (r s : Measure S) [IsFiniteMeasure r] [IsFiniteMeasure s]
    (hR : CountablyGeneratedAC P r) (hS : CountablyGeneratedAC P s)
    (hM : r.map p≤μ.restrict Uᶜ) (hN : s.map p≤μ.restrict Uᶜ) :
    (r.map q)⊓(s.map q)=(r⊓s).map q := by
  obtain ⟨a,b,ha,hb,hSing⟩ := finite_measures_common_plus_singular r s
  have hA : a≤r := ha ▸ Measure.le_add_left le_rfl
  have hB : b≤s := hb ▸ Measure.le_add_left le_rfl
  letI : IsFiniteMeasure a := isFiniteMeasure_of_le _ hA
  letI : IsFiniteMeasure b := isFiniteMeasure_of_le _ hB
  have hSym := observation_loss_outside_two_patch hp hq ht hpt hU hGreat a b
    (hR.mono hA) (hS.mono hB) ((Measure.map_mono hA hp).trans hM) ((Measure.map_mono hB hp).trans hN) hSing
  calc
    _ = ((r⊓s).map q+a.map q)⊓((r⊓s).map q+b.map q) := by
      rw [← Measure.map_add _ _ hq,← Measure.map_add _ _ hq,← ha,← hb]
    _ = _ := common_part_add_meet_of_singular _ _ _ hSym

include hp hq ht hpt in
theorem observation_meet_restrict_complement {U : Set X} (hU : MeasurableSet U)
    (hGreat : ∀ A, CommonObservationPatch P p q μ 2 A → μ (A\U)=0)
    (r s : Measure S) [IsFiniteMeasure r] [IsFiniteMeasure s]
    (hR : CountablyGeneratedAC P r) (hS : CountablyGeneratedAC P s)
    (hM : r.map p≤μ) (hN : s.map p≤μ) :
    (r.map q⊓s.map q).restrict (t ⁻¹' Uᶜ) = ((r⊓s).map q).restrict (t ⁻¹' Uᶜ) := by
  have he : q ⁻¹' (t ⁻¹' Uᶜ)=p ⁻¹' Uᶜ := by rw [hpt]; rfl
  have hD : MeasurableSet (t ⁻¹' Uᶜ) := ht hU.compl
  rw [finite_measure_restrict_meet _ _ hD,Measure.restrict_map hq hD,Measure.restrict_map hq hD,
    Measure.restrict_map hq hD,he,finite_measure_restrict_meet _ _ (hp hU.compl)]
  apply observation_meet_outside_two_patch hp hq ht hpt hU hGreat _ _
    (hR.mono Measure.restrict_le_self) (hS.mono Measure.restrict_le_self)
  · rw [← Measure.restrict_map hp hU.compl]
    exact Measure.restrict_mono_measure hM _
  · rw [← Measure.restrict_map hp hU.compl]
    exact Measure.restrict_mono_measure hN _

#print axioms finite_measures_common_plus_singular
#print axioms observation_meet_outside_two_patch
#print axioms observation_meet_restrict_complement
end PairRecovery

section ExactPairLoss
variable {S X V Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace V]
variable {P : Y→Measure S} [∀ i,IsFiniteMeasure (P i)]
variable {p : S→X} {q : S→V} {t : V→X}
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hp : Measurable p) (hq : Measurable q) (ht : Measurable t) (hpt : p=t∘q)
variable (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hq ht hpt in
theorem observation_pair_loss_le {U : Set X} (hU : MeasurableSet U)
    (hGreat : ∀ A, CommonObservationPatch P p q μ 2 A → μ (A\U)=0)
    (r s : Measure S) [IsFiniteMeasure r] [IsFiniteMeasure s]
    (hR : CountablyGeneratedAC P r) (hS : CountablyGeneratedAC P s)
    (hM : r.map p≤μ) (hN : s.map p≤μ) :
    overlapDistance r s-overlapDistance (r.map q) (s.map q)≤μ.real U := by
  let ω := (r⊓s).map q
  let ν := r.map q⊓s.map q
  let T := t ⁻¹' U
  have hT : MeasurableSet T := ht hU
  have hm : ν.restrict Tᶜ=ω.restrict Tᶜ := by
    unfold T
    rw [← preimage_compl]
    exact observation_meet_restrict_complement hp hq ht hpt hU hGreat r s hR hS hM hN
  have hme : ν.real Tᶜ=ω.real Tᶜ := by
    have h := congrArg (fun v : Measure V => v.real univ) hm
    simpa only [measureReal_def,Measure.restrict_apply_univ] using h
  have htq : ν.map t≤μ := by
    have h := Measure.map_mono (inf_le_left : ν≤r.map q) ht
    rw [Measure.map_map ht hq,← hpt] at h
    exact h.trans hM
  have hμ : ν.real T≤μ.real U := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [← Measure.map_apply ht hU]
    exact htq U
  have hν := measureReal_add_measureReal_compl (μ:=ν) hT
  have hω := measureReal_add_measureReal_compl (μ:=ω) hT
  have hν0 : 0≤ω.real T := measureReal_nonneg
  have hMap (u : Measure S) : (u.map q).real univ=u.real univ := by
    rw [measureReal_def,Measure.map_apply hq MeasurableSet.univ,preimage_univ,measureReal_def]
  change r.real univ-(r⊓s).real univ-((r.map q).real univ-ν.real univ)≤_
  rw [hMap r,← hMap (r⊓s)]
  change r.real univ-ω.real univ-(r.real univ-ν.real univ)≤_
  linarith

include hp hq hP hFull in
theorem common_observation_pair_attains {U : Set X}
    (hU : CommonObservationPatch P p q μ 2 U) (i₀ : Y) :
    ∃ i j, (P i).map q=(P j).map q ∧ overlapDistance (P i) (P j)=μ.real U := by
  obtain ⟨hUm,r,hR,hM,hS,hQ⟩ := hU
  let κ := (P i₀).restrict (p ⁻¹' Uᶜ)
  let u (k : Fin 2) := κ+r k
  have hMap (k : Fin 2) : (u k).map p=μ := by
    unfold u κ
    rw [Measure.map_add _ _ hp,← Measure.restrict_map hp hUm.compl,hP,hM,add_comm,
      Measure.restrict_add_restrict_compl hUm]
  letI (k : Fin 2) : IsFiniteMeasure (u k) := measure_solidHull_finite hp (hMap k).le
  choose d hd using fun k => hFull (u k)
    (((CountablyGeneratedAC.generator P i₀).mono Measure.restrict_le_self).add (hR k)) (hMap k)
  refine ⟨d 0,d 1,?_,?_⟩
  · rw [hd,hd]
    unfold u
    rw [Measure.map_add _ _ hq,Measure.map_add _ _ hq,hQ 0 1]
  · have hκ : (u 0)⊓(u 1)=κ :=
      common_part_add_meet_of_singular κ _ _ (hS (by decide : (0:Fin 2)≠1))
    have hTot : (u 0).real univ=μ.real univ := by
      have h := congrArg (fun v : Measure X => v.real univ) (hMap 0)
      simpa [measureReal_def,Measure.map_apply hp MeasurableSet.univ] using h
    have hR' : κ.real univ=μ.real Uᶜ := by
      unfold κ
      rw [measureReal_def,Measure.restrict_apply_univ,← Measure.map_apply hp hUm.compl,hP,measureReal_def]
    rw [hd,hd,overlapDistance]
    change (u 0).real univ - ((u 0)⊓(u 1)).real univ=_
    rw [hκ,hTot,hR',← measureReal_add_measureReal_compl (μ:=μ) hUm,add_sub_cancel_right]

include hp hq ht hpt hP hFull in
/-- The two actual maximum clauses of the printed minimax theorem.
This does not yet claim the simultaneous minimax section. -/
theorem exact_observation_pair_loss_maxima {U : Set X}
    (hU : CommonObservationPatch P p q μ 2 U)
    (hGreat : ∀ A, CommonObservationPatch P p q μ 2 A → μ (A\U)=0) (i₀ : Y) :
    IsGreatest {z : ℝ | ∃ i j, z=overlapDistance (P i) (P j)-
      overlapDistance ((P i).map q) ((P j).map q)} (μ.real U) ∧
    IsGreatest {z : ℝ | ∃ i j, (P i).map q=(P j).map q ∧ z=overlapDistance (P i) (P j)} (μ.real U) := by
  obtain ⟨i,j,hEq,hDist⟩ := common_observation_pair_attains hp hq hP hFull hU i₀
  have hB (i j : Y) : overlapDistance (P i) (P j)-
      overlapDistance ((P i).map q) ((P j).map q)≤μ.real U :=
    observation_pair_loss_le hp hq ht hpt hU.1 hGreat _ _
      (CountablyGeneratedAC.generator P i) (CountablyGeneratedAC.generator P j) (hP i).le (hP j).le
  have hZ (ν : Measure V) : overlapDistance ν ν=0 := by simp [overlapDistance]
  refine ⟨⟨⟨i,j,?_⟩,?_⟩,⟨⟨i,j,hEq,hDist.symm⟩,?_⟩⟩
  · rw [hEq,hZ,sub_zero,hDist]
  · rintro z ⟨a,b,rfl⟩
    exact hB a b
  · rintro z ⟨a,b,he,rfl⟩
    have h := hB a b
    rwa [he,hZ,sub_zero] at h

#print axioms observation_pair_loss_le
#print axioms common_observation_pair_attains
#print axioms exact_observation_pair_loss_maxima
end ExactPairLoss
end
end InvariantsAndUniversality.MeasureGeometry
