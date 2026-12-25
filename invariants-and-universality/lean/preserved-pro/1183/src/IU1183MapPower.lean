module
public import IU1183MapPull
public import IU1183Classification
@[expose] public section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal Cardinal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open RelativeFairOrdinals RelativeDivisibility
set_option maxHeartbeats 1200000
universe u
variable {X : Type u} [m : MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Singular replicas may be reweighted separately before forming the product. -/
theorem mapSpace_singular_product {I : Type*} [Countable I] (R : I → Measure X)
    [∀ i, IsFiniteMeasure (R i)] (h : ∀ i, R i ≪ μ)
    (hd : Pairwise fun i j => (R i).MutuallySingular (R j))
    (hc : μ ≪ Measure.sum R) (J : Type*) [Nonempty J] :
    Nonempty (MapSpace μ J ≃ₜ ((i : I) → MapSpace (R i) J)) := by
  obtain ⟨A,mA,dA,hA⟩ := finite_singular_observable_carriers R hd
  have hcover : ∀ᵐ x ∂μ, ∃ i, x ∈ A i := by
    apply ae_iff.mpr
    apply hc
    apply Measure.sum_apply_eq_zero.mpr
    intro i
    exact measure_mono_null (fun _ hx hi => hx ⟨i,hi⟩) (hA i)
  obtain ⟨e⟩ := mapSpace_patches J mA dA hcover
  have ac (i : I) : R i ≪ μ.restrict (A i) := by
    have he : (R i).restrict (A i) = R i :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hA i))
    exact he ▸ (h i).restrict (A i)
  have ca (i : I) : μ.restrict (A i) ≪ R i := by
    intro E hE
    rw [Measure.restrict_apply' (mA i)]
    apply hc
    apply Measure.sum_apply_eq_zero.mpr
    intro j
    by_cases he : j = i
    · subst j
      exact measure_mono_null inter_subset_left hE
    · exact measure_mono_null (fun _ hx => disjoint_left.mp (dA (Ne.symm he)) hx.2) (hA j)
  exact ⟨e.trans (Homeomorph.piCongrRight fun i => mapSpace_of_equivalent (ac i) (ca i) J)⟩

/-- The trivial observable field cannot generate the events of a positive
splittable measure even modulo null sets. -/
theorem positive_homogeneous_type {κ : Cardinal.{u}} (ha : Splittable μ)
    (hm : RelativelyHomogeneous μ ⊥ univ κ) : 0 < κ := by
  apply bot_lt_iff_ne_bot.mpr
  intro h0
  change κ = 0 at h0
  have hp : 0 < μ.real univ := ENNReal.toReal_pos hm.2.1 (measure_ne_top _ _)
  obtain ⟨A,mA,_,ha0,ha1⟩ := ha univ MeasurableSet.univ hp
  have hz : RelativelyHomogeneous μ ⊥ univ 0 := h0 ▸ hm
  obtain ⟨V,mV,hV⟩ := homogeneous_zero_complete hz A mA
  have eq : μ.real V = μ.real A := measureReal_congr (hV.mono fun _ h => propext h)
  rcases MeasurableSpace.measurableSet_bot_iff.mp mV with rfl | rfl
  · rw [← eq,measureReal_empty] at ha0
    exact lt_irrefl _ ha0
  · exact ha1.ne eq.symm

/-- The homogeneous result follows from the physical replicas and the complete
fair charts, using convergence in measure on the original representatives. -/
theorem homogeneous_mapSpace_power {κ : Cardinal.{u}} (ha : Splittable μ)
    (hm : RelativelyHomogeneous μ ⊥ univ κ) (J : Type*) [Nonempty J] :
    Nonempty (MapSpace μ J ≃ₜ (ℕ → MapSpace μ J)) := by
  obtain ⟨R,hR,hd,hc⟩ := physical_replicate_positive_type_recovered μ ⊥ bot_le κ
    (positive_homogeneous_type ha hm) hm
  let : ∀ i, IsFiniteMeasure (R i) := fun i => (hR i).1
  obtain ⟨e⟩ := mapSpace_singular_product R (fun i => (hR i).2.1) hd hc J
  have f (i : ℕ) : Nonempty (MapSpace (R i) J ≃ᵢ MapSpace μ J) :=
    mapSpace_same_chart hm (hR i).2.2.2 (hR i).2.2.1 J
  exact ⟨e.trans (Homeomorph.piCongrRight (Y₂ := fun _ => MapSpace μ J)
    fun i => (Classical.choice (f i)).toHomeomorph)⟩

/-- A maximal disjoint family of positive homogeneous patches is countable
and covers almost everywhere. No homogeneity of the entire base is needed. -/
theorem homogeneous_patches (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ S : Set (Set X), Countable S ∧
      (∀ A : S, ∃ κ, RelativelyHomogeneous μ ⊥ A.1 κ) ∧
      (Pairwise fun A B : S => Disjoint A.1 B.1) ∧
      ∀ᵐ x ∂μ, ∃ A : S, x ∈ A.1 := by
  classical
  let P := {A : Set X | ∃ κ, RelativelyHomogeneous μ ⊥ A κ}
  let K := {S : Set (Set X) | S ⊆ P ∧ S.Pairwise Disjoint}
  obtain ⟨S,hs⟩ := zorn_subset K (fun C hC hchain => by
    refine ⟨⋃₀ C,⟨?_,?_⟩,fun s h => subset_sUnion_of_mem h⟩
    · intro A hA
      obtain ⟨s,hs,ha⟩ := mem_sUnion.mp hA
      exact (hC hs).1 ha
    · intro A hA B hB hab
      obtain ⟨s,hs,ha⟩ := mem_sUnion.mp hA
      obtain ⟨t,ht,hb⟩ := mem_sUnion.mp hB
      rcases eq_or_ne s t with rfl | ne
      · exact (hC hs).2 ha hb hab
      rcases hchain hs ht ne with h | h
      · exact (hC ht).2 (h ha) hb hab
      · exact (hC hs).2 ha (h hb) hab)
  have homo (A : S) : ∃ κ, RelativelyHomogeneous μ ⊥ A.1 κ := hs.1.1 A.2
  have mA (A : S) : MeasurableSet A.1 := (homo A).choose_spec.1
  have dA : Pairwise fun A B : S => Disjoint A.1 B.1 :=
    fun A B h => hs.1.2 A.2 B.2 (fun e => h (Subtype.ext e))
  have ct : Countable S := by
    have h := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top₀ μ
      (As := fun A : S => A.1) (fun A => (mA A).nullMeasurableSet)
      (fun _ _ h => (dA h).aedisjoint) (measure_ne_top _ _)
    exact Set.countable_univ_iff.mp (h.mono fun A _ => pos_iff_ne_zero.mpr (homo A).choose_spec.2.1)
  refine ⟨S,ct,homo,dA,?_⟩
  let U := ⋃ A : S, A.1
  have mU : MeasurableSet U := MeasurableSet.iUnion mA
  suffices μ Uᶜ = 0 by
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ U from ae_iff.mpr this] with x hx
    exact mem_iUnion.mp hx
  by_contra h
  obtain ⟨D,sub,κ,H⟩ := exists_positive_homogeneous_restriction μ ⊥ mU.compl h
  have sep (A : Set X) (ha : A ∈ S) : Disjoint D A :=
    disjoint_left.mpr fun _ hd hA => sub hd (mem_iUnion.mpr ⟨⟨A,ha⟩,hA⟩)
  have grow : insert D S ∈ K := by
    refine ⟨Set.insert_subset ⟨κ,H⟩ hs.1.1,?_⟩
    intro A ha B hb hn
    rcases mem_insert_iff.mp ha with rfl | haS
    · rcases mem_insert_iff.mp hb with h | hb
      · exact False.elim (hn h.symm)
      · exact sep _ hb
    · rcases mem_insert_iff.mp hb with rfl | hb
      · exact (sep _ haS).symm
      · exact hs.1.2 haS hb hn
  have hD := hs.2 grow (subset_insert _ _) (mem_insert _ _)
  exact H.2.1 (by rw [show D = ∅ from disjoint_self.mp (sep D hD),measure_empty])

/-- A countable self-power homeomorphism for the actual discrete-label
map space of any finite atomless measure, including the null case. -/
theorem mapSpace_power (μ : Measure X) [IsFiniteMeasure μ] (ha : Splittable μ)
    (J : Type*) [Nontrivial J] : Nonempty (MapSpace μ J ≃ₜ (ℕ → MapSpace μ J)) := by
  obtain ⟨S,ct,h,d,c⟩ := homogeneous_patches μ
  choose κ H using h
  let Y (i : S) := MapSpace (μ.restrict i.1) J
  obtain ⟨e⟩ := mapSpace_patches (A := fun i : S => i.1) J (fun i => (H i).1) d c
  let f (i : S) : Y i ≃ₜ (ℕ → Y i) :=
    Classical.choice (homogeneous_mapSpace_power (ha.restrict (H i).1) (H i).restrict J)
  let swap : ((i : S) → ℕ → Y i) ≃ₜ (ℕ → (i : S) → Y i) :=
    { toFun := fun x n i => x i n
      invFun := fun x i n => x n i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi fun n => continuous_pi fun i =>
        (continuous_apply n).comp (continuous_apply i)
      continuous_invFun := continuous_pi fun i => continuous_pi fun n =>
        (continuous_apply i).comp (continuous_apply n) }
  exact ⟨((e.trans (Homeomorph.piCongrRight f)).trans swap).trans
    (Homeomorph.piCongrRight (Y₂ := fun _ : ℕ => MapSpace μ J) fun _ => e.symm)⟩

#print axioms mapSpace_singular_product
#print axioms positive_homogeneous_type
#print axioms homogeneous_mapSpace_power
#print axioms homogeneous_patches
#print axioms mapSpace_power
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
