module
public import Mathlib.MeasureTheory.Measure.SubFinite
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

open Set MeasureTheory Filter
open scoped ENNReal
namespace InvariantsAndUniversality.MeasureGeometry.RelativeDivisibility
noncomputable section

/-- The observable sigma-field on the same underlying point set. -/
structure View (X : Type*) (_small : MeasurableSpace X) where
  point : X
instance (X : Type*) (small : MeasurableSpace X) : MeasurableSpace (View X small) :=
  small.comap View.point

variable {X : Type*} [large : MeasurableSpace X] {small : MeasurableSpace X}

/-- The actual observable law of one event, without a conditional point
space or disintegration. -/
def viewMap (X : Type*) (small : MeasurableSpace X) : X → View X small := View.mk

theorem viewMap_measurable (h : small ≤ large) :
    @Measurable X (View X small) large _ (viewMap X small) := by
  intro U hU
  obtain ⟨V,hV,rfl⟩ := hU
  exact h V hV

theorem view_covers_observable (_h : small ≤ large) {V : Set X}
    (hV : @MeasurableSet X small V) :
    ∃ U : Set (View X small), MeasurableSet U ∧ viewMap X small ⁻¹' U = V := by
  exact ⟨View.point ⁻¹' V, ⟨V,hV,rfl⟩, rfl⟩

def observable (μ : @Measure X large) (_h : small ≤ large) (A : Set X) :
    Measure (View X small) := @Measure.map X (View X small) large _ (viewMap X small) (@Measure.restrict X large μ A)

@[simp] theorem observable_apply (μ : @Measure X large) (h : small ≤ large)
    (A : Set X) {V : Set (View X small)} (hV : MeasurableSet V) :
    observable (large := large) μ h A V = μ ((viewMap X small ⁻¹' V) ∩ A) := by
  change (@Measure.map X (View X small) large _ (viewMap X small)
    (@Measure.restrict X large μ A)) V = _
  rw [@Measure.map_apply X (View X small) large _ _ _
    (viewMap_measurable (large := large) h) _ hV]
  exact @Measure.restrict_apply X large μ A _ (viewMap_measurable (large := large) h hV)

@[simp] theorem observable_total (μ : @Measure X large) (h : small ≤ large) (A : Set X) :
    observable (large := large) μ h A Set.univ = μ A := by
  rw [observable_apply (large := large) μ h A MeasurableSet.univ, Set.preimage_univ, Set.univ_inter]

instance observableFinite (μ : @Measure X large) [@IsFiniteMeasure X large μ] (h : small ≤ large)
    (A : Set X) : IsFiniteMeasure (observable (large := large) μ h A) where
  measure_univ_lt_top := (observable_total (large := large) μ h A).symm ▸ measure_lt_top μ A

theorem observable_mono (μ : @Measure X large) (h : small ≤ large) {A B : Set X}
    (hAB : A ⊆ B) : observable (large := large) μ h A ≤ observable (large := large) μ h B := by
  refine Measure.le_iff.mpr fun V hV => ?_
  rw [observable_apply (large := large) μ h A hV, observable_apply (large := large) μ h B hV]
  exact measure_mono (Set.inter_subset_inter_right _ hAB)

theorem observable_cut (μ : @Measure X large) (h : small ≤ large) (A : Set X)
    {V : Set (View X small)} (hV : MeasurableSet V) :
    observable (large := large) μ h (A∩(viewMap X small ⁻¹' V)) = (observable (large := large) μ h A).restrict V := by
  refine Measure.ext fun W hW => ?_
  rw [observable_apply (large := large) μ h _ hW, Measure.restrict_apply hW,
    observable_apply (large := large) μ h A (hW.inter hV)]
  congr 1
  simp only [preimage_inter, inter_assoc, inter_comm]

theorem observable_union (μ : @Measure X large) (h : small ≤ large) {A B : Set X}
    (hAB : Disjoint A B) (hB : @MeasurableSet X large B) :
    observable (large := large) μ h (A∪B) = observable (large := large) μ h A + observable (large := large) μ h B := by
  simp only [observable, Measure.restrict_union hAB hB, Measure.map_add _ _ (viewMap_measurable (large := large) h)]

theorem observable_diff (μ : @Measure X large) (h : small ≤ large) {A B : Set X}
    (hA : @MeasurableSet X large A) (hB : @MeasurableSet X large B) (hBA : B⊆A) :
    observable (large := large) μ h B + observable (large := large) μ h (A \ B) = observable (large := large) μ h A := by
  rw [← observable_union (large := large) μ h Set.disjoint_sdiff_right (hA.diff hB), Set.union_sdiff_cancel hBA]

/-- A concrete presentation of "there is no positive relative atom."
Every positive actual event has a measurable subevent which is not
an observable cut of it, even after discarding null sets. -/
def RelativeAtomless (μ : @Measure X large) (small : MeasurableSpace X) : Prop :=
  ∀ A : Set X, @MeasurableSet X large A → μ A ≠ 0 →
    ∃ B : Set X, @MeasurableSet X large B ∧ B ⊆ A ∧
      ∀ V : Set (View X small), MeasurableSet V →
        ¬ (∀ᵐ x ∂μ, x∈B ↔ x∈A∩(viewMap X small ⁻¹' V))

theorem exists_observable_overlap (μ : @Measure X large) (h : small ≤ large)
    (hless : RelativeAtomless (large := large) μ small) {A : Set X} (hA : @MeasurableSet X large A) (hp : μ A ≠ 0) :
    ∃ B : Set X, @MeasurableSet X large B ∧ B⊆A ∧
      ¬ (observable (large := large) μ h B).MutuallySingular (observable (large := large) μ h (A \ B)) := by
  obtain ⟨B,hB,hBA,hBwrong⟩ := hless A hA hp
  refine ⟨B,hB,hBA,?_⟩
  rintro ⟨V,hV,hBV,hRV⟩
  rw [observable_apply (large := large) μ h B hV] at hBV
  rw [observable_apply (large := large) μ h (A \ B) hV.compl] at hRV
  have hz (S : Set X) (hs : μ S=0) : ∀ᵐ x ∂μ, x∉S := by
    rw [ae_iff]
    change μ {x | ¬¬(x∈S)}=0
    simpa only [not_not, Set.ofPred_mem_eq] using hs
  have e₁ := hz _ hBV
  have e₂ := hz _ hRV
  apply hBwrong Vᶜ hV.compl
  filter_upwards [e₁,e₂] with x hx₁ hx₂
  constructor
  · intro hx
    exact ⟨hBA hx, fun hxV => hx₁ ⟨hxV,hx⟩⟩
  · rintro ⟨hxA,hxV⟩
    by_contra hxB
    exact hx₂ ⟨hxV,hxA,hxB⟩

/-- Compare any two finite visible measures on a measurable cut and its
complement using their densities against their common sum. -/
theorem finite_comparison_cut {Y : Type*} [MeasurableSpace Y]
    (α β : Measure Y) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    ∃ V : Set Y, MeasurableSet V ∧
      α.restrict V ≤ β.restrict V ∧ β.restrict Vᶜ ≤ α.restrict Vᶜ := by
  let γ := α+β
  have hαγ : α ≪ γ := Measure.absolutelyContinuous_of_le (Measure.le_iff.mpr fun S _ => by dsimp [γ]; exact le_self_add)
  have hβγ : β ≪ γ := Measure.absolutelyContinuous_of_le (Measure.le_iff.mpr fun S _ => by dsimp [γ]; exact le_add_self)
  let V : Set Y := {x | α.rnDeriv γ x ≤ β.rnDeriv γ x}
  have hV : MeasurableSet V := measurableSet_le (Measure.measurable_rnDeriv _ _)
    (Measure.measurable_rnDeriv _ _)
  refine ⟨V,hV,?_,?_⟩
  · rw [← Measure.withDensity_rnDeriv_eq _ _ hαγ,
      ← Measure.withDensity_rnDeriv_eq β γ hβγ, restrict_withDensity hV,
      restrict_withDensity hV]
    exact withDensity_mono ((ae_restrict_iff' hV).mpr (ae_of_all _ fun _ hx => hx))
  · rw [← Measure.withDensity_rnDeriv_eq _ _ hβγ,
      ← Measure.withDensity_rnDeriv_eq α γ hαγ, restrict_withDensity hV.compl,
      restrict_withDensity hV.compl]
    exact withDensity_mono ((ae_restrict_iff' hV.compl).mpr
      (ae_of_all _ fun _ hx => le_of_not_ge hx))

theorem observable_small_positive (μ : @Measure X large) [@IsFiniteMeasure X large μ]
    (h : small ≤ large) (hless : RelativeAtomless (large := large) μ small)
    {A : Set X} (hA : @MeasurableSet X large A) (hp : μ A ≠ 0) :
    ∃ B : Set X, @MeasurableSet X large B ∧ B⊆A ∧ μ B≠0 ∧
      observable (large := large) μ h B ≤ (2:ENNReal)⁻¹ • observable (large := large) μ h A := by
  obtain ⟨D,hD,hDA,hd⟩ := exists_observable_overlap (large := large) μ h hless hA hp
  let a := observable (large := large) μ h D
  let b := observable (large := large) μ h (A \ D)
  obtain ⟨V,hV,hav,hbv⟩ := finite_comparison_cut a b
  let U := viewMap X small ⁻¹' V
  have hU : @MeasurableSet X large U := viewMap_measurable (large := large) h hV
  let D₁ := D∩U
  let D₂ := (A \ D)∩Uᶜ
  have hD₁ : @MeasurableSet X large D₁ := hD.inter hU
  have hD₂ : @MeasurableSet X large D₂ := (hA.diff hD).inter hU.compl
  have hdis : Disjoint D₁ D₂ := Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right
  have eq₁ : observable (large := large) μ h D₁ = a.restrict V := observable_cut (large := large) μ h _ hV
  have eq₂ : observable (large := large) μ h D₂ = b.restrict Vᶜ := observable_cut (large := large) μ h _ hV.compl
  have hp₁ : observable (large := large) μ h (D₁∪D₂) = a.restrict V + b.restrict Vᶜ := by
    rw [observable_union (large := large) μ h hdis hD₂,eq₁,eq₂]
  refine ⟨D₁∪D₂,hD₁.union hD₂,
    Set.union_subset (Set.Subset.trans inter_subset_left hDA)
      (Set.Subset.trans inter_subset_left sdiff_subset),?_,?_⟩
  · intro hh
    have e : observable (large := large) μ h (D₁∪D₂) univ = 0 := (observable_total (large := large) μ h _).trans hh
    rw [hp₁, Measure.add_apply, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, add_eq_zero] at e
    exact hd ⟨V,hV,e.1,e.2⟩
  · have eqAB : a+b = observable (large := large) μ h A := observable_diff (large := large) μ h hA hD hDA
    have hdouble : observable (large := large) μ h (D₁∪D₂) + observable (large := large) μ h (D₁∪D₂) ≤
        observable (large := large) μ h A := by
      calc
        _ = (a.restrict V+b.restrict Vᶜ)+(a.restrict V+b.restrict Vᶜ) := by rw [hp₁]
        _ = (a.restrict V+b.restrict Vᶜ)+(b.restrict Vᶜ+a.restrict V) := by
          rw [add_comm (a.restrict V) (b.restrict Vᶜ)]
        _ ≤ (a.restrict V+b.restrict Vᶜ)+(a.restrict Vᶜ+b.restrict V) :=
          add_le_add_right (add_le_add hbv hav) _
        _ = (a.restrict V+a.restrict Vᶜ)+(b.restrict V+b.restrict Vᶜ) := by ac_rfl
        _ = _ := by rw [Measure.restrict_add_restrict_compl hV,
          Measure.restrict_add_restrict_compl hV, eqAB]
    refine Measure.le_iff.mpr fun W hW => ?_
    have hww := (Measure.le_iff.mp hdouble) W hW
    rw [Measure.add_apply, ← two_mul] at hww
    rw [Measure.smul_apply, smul_eq_mul, mul_comm]
    exact (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).2
      (by simpa only [mul_comm] using hww)

theorem observable_arbitrarily_small_positive (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (h : small ≤ large)
    (hless : RelativeAtomless (large := large) μ small) {A : Set X}
    (hA : @MeasurableSet X large A) (hp : μ A ≠ 0) (n : ℕ) :
    ∃ B : Set X, @MeasurableSet X large B ∧ B⊆A ∧ μ B≠0 ∧
      observable (large := large) μ h B ≤ ((2:ENNReal)⁻¹)^n • observable (large := large) μ h A := by
  induction n with
  | zero => exact ⟨A,hA,Subset.rfl,hp,by rw [pow_zero,one_smul]⟩
  | succ n ih =>
    obtain ⟨B,hB,hBA,hBp,hBbound⟩ := ih
    obtain ⟨D,hD,hDB,hDp,hDsmall⟩ := observable_small_positive (large := large) μ h hless hB hBp
    refine ⟨D,hD,hDB.trans hBA,hDp,hDsmall.trans ?_⟩
    refine Measure.le_iff.mpr fun W hW => ?_
    have hf := Measure.le_iff.mp hBbound W hW
    rw [Measure.smul_apply, smul_eq_mul] at hf
    simp only [Measure.smul_apply, smul_eq_mul, pow_succ', mul_assoc]
    gcongr

theorem has_visible_dominance_patch {Y : Type*} [MeasurableSpace Y]
    (α σ : Measure Y) [IsFiniteMeasure α] [IsFiniteMeasure σ]
    (hασ : α ≤ σ) (hα : α ≠ 0) :
    ∃ (n : ℕ) (V : Set Y), MeasurableSet V ∧ σ V≠0 ∧
      (((2:ENNReal)⁻¹)^n : ENNReal) • σ.restrict V ≤ α.restrict V := by
  let f := α.rnDeriv σ
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hαeq : σ.withDensity f = α :=
    Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hασ)
  let V (n : ℕ) : Set Y := {x | ((2:ENNReal)⁻¹)^n ≤ f x}
  have hV (n) : MeasurableSet (V n) := measurableSet_le measurable_const hf
  have hchoose : ∃ n, σ (V n) ≠ 0 := by
    by_contra! hall
    have hnull : σ (⋃ n, V n) = 0 := measure_iUnion_null hall
    have hfae : f =ᵐ[σ] 0 := by
      have havoid : ∀ᵐ x ∂σ, x∉ ⋃ n, V n := by
        rw [ae_iff]
        change σ {x | ¬¬ (x∈⋃ n, V n)} = 0
        simpa only [not_not, Set.ofPred_mem_eq] using hnull
      filter_upwards [havoid] with x hx
      by_contra hne
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
      have hh : (n:ENNReal) ≤ (2:ENNReal)^n := by exact_mod_cast n.lt_two_pow_self.le
      apply hx
      exact mem_iUnion.mpr ⟨n, (by
        change ((2:ENNReal)⁻¹)^n ≤ f x
        rw [← ENNReal.inv_pow]
        exact (ENNReal.inv_le_inv.mpr hh).trans hn.le)⟩
    apply hα
    exact hαeq.symm.trans ((withDensity_eq_zero_iff hf.aemeasurable).2 hfae)
  obtain ⟨n,hn⟩ := hchoose
  refine ⟨n,V n,hV n,hn,?_⟩
  rw [← hαeq,restrict_withDensity (hV n)]
  refine Measure.le_iff.mpr fun W hW => ?_
  rw [Measure.smul_apply,smul_eq_mul,withDensity_apply _ hW]
  calc
    _ = ∫⁻ _ : Y, ((2:ENNReal)⁻¹)^n ∂(σ.restrict (V n)).restrict W := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ _ := lintegral_mono_ae (ae_restrict_of_ae ((ae_restrict_iff' (hV n)).mpr
      (ae_of_all _ fun _ hx => hx)))

/-- Any positive observable target bounded by the available event
allows a nonnull actual subevent with no coordinatewise overspend. -/
theorem observable_positive_under_budget (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (h : small ≤ large)
    (hless : RelativeAtomless (large := large) μ small) {A : Set X}
    (hA : @MeasurableSet X large A) (α : Measure (View X small))
    (hα : α ≠ 0) (hαA : α ≤ observable (large := large) μ h A) :
    ∃ B : Set X, @MeasurableSet X large B ∧ B⊆A ∧ μ B≠0 ∧
      observable (large := large) μ h B ≤ α := by
  let : IsFiniteMeasure α := isFiniteMeasure_of_le _ hαA
  obtain ⟨n,V,hV,hVp,hVle⟩ :=
    has_visible_dominance_patch α (observable (large := large) μ h A) hαA hα
  let U := viewMap X small ⁻¹' V
  have hAU : @MeasurableSet X large (A∩U) :=
    hA.inter (viewMap_measurable (large := large) h hV)
  have hcut : observable (large := large) μ h (A∩U) =
      (observable (large := large) μ h A).restrict V := observable_cut (large := large) μ h A hV
  have hpos : μ (A∩U)≠0 := by
    rw [← observable_total (large := large) μ h (A∩U),hcut,Measure.restrict_apply_univ]
    exact hVp
  obtain ⟨B,hB,hBA,hBp,hBle⟩ :=
    observable_arbitrarily_small_positive (large := large) μ h hless hAU hpos n
  refine ⟨B,hB,hBA.trans inter_subset_left,hBp,?_⟩
  rw [hcut] at hBle
  exact hBle.trans (hVle.trans Measure.restrict_le_self)

theorem observable_iUnion_bound (μ : @Measure X large) (h : small ≤ large)
    (B : ℕ→Set X) (hmon : Monotone B) (α : Measure (View X small))
    (hα : ∀ n, observable (large := large) μ h (B n) ≤ α) :
    observable (large := large) μ h (⋃ n, B n) ≤ α := by
  refine Measure.le_iff.mpr fun V hV => ?_
  change (@Measure.map X (View X small) large _ (viewMap X small)
    (@Measure.restrict X large μ (⋃ n, B n))) V ≤ α V
  rw [@Measure.map_apply X (View X small) large _ _ _
    (viewMap_measurable (large := large) h) _ hV,
    @Measure.restrict_iUnion_apply_eq_iSup X ℕ large μ _ _ hmon.directed_le _
      (viewMap_measurable (large := large) h hV)]
  refine iSup_le fun n => ?_
  rw [@Measure.restrict_apply X large μ _ _ (viewMap_measurable (large := large) h hV)]
  rw [← observable_apply (large := large) μ h (B n) hV]
  exact Measure.le_iff.mp (hα n) V hV

/-- Every observable sublaw is attained by one actual subevent in a
relatively atomless finite law. The result is over arbitrary measurable
spaces and places no regularity condition on the observable subfield. -/
theorem exact_observable_divisibility (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (h : small ≤ large)
    (hless : RelativeAtomless (large := large) μ small)
    {A : Set X} (hA : @MeasurableSet X large A) (α : Measure (View X small))
    (hα : α ≤ observable (large := large) μ h A) :
    ∃ B : Set X, @MeasurableSet X large B ∧ B⊆A ∧
      observable (large := large) μ h B = α := by
  classical
  let Obs := observable (large := large) μ h
  let Ok (B : Set X) : Prop := @MeasurableSet X large B ∧ B⊆A ∧ Obs B≤α
  have hEmpty : Ok ∅ := by
    refine ⟨@MeasurableSet.empty X large,Set.empty_subset _,?_⟩
    have e : Obs ∅ = 0 := Measure.measure_univ_eq_zero.mp
      (by rw [show Obs ∅ univ = μ ∅ from observable_total (large := large) μ h _, measure_empty])
    rw [e]
    exact Measure.le_iff.mpr fun V _ => show (0:ENNReal) ≤ α V from bot_le
  let State := {B : Set X // Ok B}
  have hN (S : State) (n : ℕ) :
      ∃ T : State, S.1⊆T.1 ∧ ∀ R : State, S.1⊆R.1 →
        μ.real R.1 ≤ μ.real T.1 + 1/(n+1:ℝ) := by
    let P : Set ℝ := {u | ∃ R : State, S.1⊆R.1 ∧ μ.real R.1=u}
    have hPN : P.Nonempty := ⟨μ.real S.1,S,Subset.rfl,rfl⟩
    have hPB : BddAbove P := ⟨μ.real A, by
      rintro u ⟨R,_,rfl⟩
      exact measureReal_mono R.2.2.1⟩
    have hε : (0:ℝ) < 1/(n+1:ℝ) := by positivity
    obtain ⟨_,⟨T,hST,rfl⟩,hT⟩ := exists_lt_of_lt_csSup hPN
      (show sSup P - 1/(n+1:ℝ) < sSup P by linarith)
    refine ⟨T,hST,fun R hSR => ?_⟩
    have hR : μ.real R.1 ≤ sSup P := le_csSup hPB ⟨R,hSR,rfl⟩
    linarith
  choose next hnext using hN
  let T : ℕ → State := fun n => Nat.rec ⟨∅,hEmpty⟩ (fun j S => next S j) n
  have ht (n : ℕ) : T (n+1) = next (T n) n := rfl
  have hmon : Monotone fun n => (T n).1 := monotone_nat_of_le_succ
    fun n => by rw [ht]; exact (hnext (T n) n).1
  let B : Set X := ⋃ n, (T n).1
  have hB : @MeasurableSet X large B := @MeasurableSet.iUnion _ _ large _ _
    (fun n => (T n).2.1)
  have hBA : B⊆A := iUnion_subset fun n => (T n).2.2.1
  have hBb : Obs B ≤ α := observable_iUnion_bound (large := large) μ h _
    hmon α fun n => (T n).2.2.2
  refine ⟨B,hB,hBA,?_⟩
  by_contra hne
  let δ := α - Obs B
  have hδsum : δ + Obs B = α := Measure.sub_add_cancel_of_le hBb
  have hδ : δ≠0 := by
    intro hzero
    rw [hzero,zero_add] at hδsum
    exact hne hδsum
  have hcompose : Obs B + Obs (A \ B) = Obs A :=
    observable_diff (large := large) μ h hA hB hBA
  have hδle : δ ≤ Obs (A \ B) := by
    refine Measure.sub_le_of_le_add ?_
    rw [add_comm, hcompose]
    exact hα
  have hdiff : @MeasurableSet X large (A \ B) := hA.diff hB
  obtain ⟨D,hD,hDsub,hDnonzero,hDb⟩ :=
    observable_positive_under_budget (large := large) μ h hless hdiff δ hδ hδle
  have hDdisj : Disjoint B D :=
    Set.disjoint_sdiff_right.mono_right hDsub
  have hCD : Obs (B∪D) ≤ α := by
    change observable (large := large) μ h (B∪D) ≤ α
    rw [observable_union (large := large) μ h hDdisj hD]
    calc
      _ ≤ δ + Obs B := by rw [add_comm]; exact add_le_add_left hDb _
      _ = α := hδsum
  let R : State := ⟨B∪D,hB.union hD,
    Set.union_subset hBA (hDsub.trans sdiff_subset),hCD⟩
  have hDpos : 0 < μ.real D := ENNReal.toReal_pos hDnonzero (measure_ne_top μ D)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hDpos
  have hBT (j : ℕ) : (T j).1⊆B := Set.subset_iUnion (fun i => (T i).1) j
  have hq := (hnext (T n) n).2 R ((hBT n).trans subset_union_left)
  rw [← ht] at hq
  have hqr : μ.real R.1 = μ.real B + μ.real D := measureReal_union hDdisj hD
  rw [hqr] at hq
  have hupper : μ.real (T (n+1)).1 ≤ μ.real B := measureReal_mono (hBT (n+1))
  linarith

#print axioms finite_comparison_cut
#print axioms exists_observable_overlap
#print axioms observable_small_positive
#print axioms has_visible_dominance_patch
#print axioms observable_positive_under_budget
#print axioms exact_observable_divisibility

theorem exact_observable_half (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (h : small ≤ large)
    (hless : RelativeAtomless (large := large) μ small)
    {A : Set X} (hA : @MeasurableSet X large A) :
    ∃ B : Set X, @MeasurableSet X large B ∧ B⊆A ∧
      observable (large := large) μ h B = (2:ENNReal)⁻¹ • observable (large := large) μ h A ∧
      observable (large := large) μ h (A \ B) = (2:ENNReal)⁻¹ • observable (large := large) μ h A := by
  let v := observable (large := large) μ h A
  let w := (2:ENNReal)⁻¹ • v
  have hww : w+w = v := by
    change (2:ENNReal)⁻¹ • v + (2:ENNReal)⁻¹ • v = v
    rw [← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
  have hwv : w ≤ v := by
    rw [← hww]
    exact Measure.le_iff.mpr fun V _ => by rw [Measure.add_apply]; exact le_self_add
  obtain ⟨B,hB,hBA,hBw⟩ :=
    exact_observable_divisibility (large := large) μ h hless hA w hwv
  have hf : IsFiniteMeasure w := isFiniteMeasure_of_le v hwv
  have he : w + observable (large := large) μ h (A \ B) = w+w := by
    calc
      _ = observable (large := large) μ h B + observable (large := large) μ h (A \ B) :=
        congrArg (fun u => u + observable (large := large) μ h (A \ B)) hBw.symm
      _ = v := observable_diff (large := large) μ h hA hB hBA
      _ = _ := hww.symm
  exact ⟨B,hB,hBA,hBw,(Measure.add_right_inj _ _ _).mp he⟩

/-- A single measurable binary partition tree implementing fair bits over
every observable cut, with actual cell identities, not a separate sampler
for each base event. Prefixes are stored in latest-bit-first order. -/
theorem exists_observable_dyadic_tree (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (h : small ≤ large)
    (hless : RelativeAtomless (large := large) μ small)
    {A : Set X} (hA : @MeasurableSet X large A) :
    ∃ P : List Bool→Set X,
      P [] = A ∧ (∀ s, @MeasurableSet X large (P s)) ∧
      (∀ s, Disjoint (P (false::s)) (P (true::s)) ∧
        P (false::s) ∪ P (true::s)=P s) ∧
      (∀ s, observable (large := large) μ h (P s) =
        ((2:ENNReal)⁻¹)^s.length • observable (large := large) μ h A) := by
  classical
  let Events := { B : Set X // @MeasurableSet X large B }
  have halves (S : Events) :=
    exact_observable_half (large := large) μ h hless S.2
  choose cut hcut hsub hfirst hrest using halves
  let child (S : Events) (b : Bool) : Events :=
    if b then ⟨cut S,hcut S⟩ else ⟨S.1 \ cut S,S.2.diff (hcut S)⟩
  let tree : List Bool→Events := fun s =>
    List.rec ⟨A,hA⟩ (fun b _ S => child S b) s
  have ht (b : Bool) (s : List Bool) : tree (b::s) = child (tree s) b := rfl
  refine ⟨fun s => (tree s).1,rfl,(fun s => (tree s).2),?_,?_⟩
  · intro s
    change Disjoint (tree (false::s)).1 (tree (true::s)).1 ∧
      (tree (false::s)).1 ∪ (tree (true::s)).1 = (tree s).1
    rw [ht,ht]
    change Disjoint ((tree s).1 \ cut (tree s)) (cut (tree s)) ∧
      ((tree s).1 \ cut (tree s)) ∪ cut (tree s) = (tree s).1
    exact ⟨Set.disjoint_sdiff_left, by
      rw [union_comm,Set.union_sdiff_cancel (hsub (tree s))]⟩
  · intro s
    induction s with
    | nil =>
      change observable (large := large) μ h A = ((2:ENNReal)⁻¹)^0 • observable (large := large) μ h A
      rw [pow_zero,one_smul]
    | cons b s ih =>
      have hc : observable (large := large) μ h (child (tree s) b).1 =
          (2:ENNReal)⁻¹ • observable (large := large) μ h (tree s).1 := by
        cases b
        · exact hrest (tree s)
        · exact hfirst (tree s)
      change observable (large := large) μ h (tree (b::s)).1 =
        ((2:ENNReal)⁻¹)^(b::s).length • observable (large := large) μ h A
      change observable (large := large) μ h (tree s).1 =
        ((2:ENNReal)⁻¹)^s.length • observable (large := large) μ h A at ih
      rw [ht,hc,ih,List.length_cons,pow_succ',mul_smul]

#print axioms exact_observable_half
#print axioms exists_observable_dyadic_tree

/-- Among all physical slices with a prescribed observable law, a single
one maximizes its observable overlap with the designated physical event
on every visible test at once. -/
theorem exact_observable_targeted_slice (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (h : small ≤ large)
    (hless : RelativeAtomless (large := large) μ small)
    {C T : Set X} (hC : @MeasurableSet X large C) (hT : @MeasurableSet X large T)
    (w : Measure (View X small)) (hw : w ≤ observable (large := large) μ h C) :
    ∃ H : Set X, @MeasurableSet X large H ∧ H⊆C ∧
      observable (large := large) μ h H = w ∧
      ∃ V : Set (View X small), MeasurableSet V ∧
        observable (large := large) μ h (H∩T) =
          (observable (large := large) μ h (C∩T)).restrict V + w.restrict Vᶜ ∧
        ∀ L : Set X, L⊆C → observable (large := large) μ h L = w →
          observable (large := large) μ h (L∩T) ≤ observable (large := large) μ h (H∩T) := by
  let Obs := observable (large := large) μ h
  let a := Obs (C∩T)
  let b := Obs (C \ T)
  have hab : a+b = Obs C := by
    have hr := observable_diff (large := large) μ h hC (hC.inter hT)
      (@Set.inter_subset_left X C T)
    have he : C \ (C∩T) = C \ T := by ext x; by_cases hx : x∈C <;> simp [hx]
    rw [he] at hr
    exact hr
  let : IsFiniteMeasure w := isFiniteMeasure_of_le _ hw
  obtain ⟨V,hV,haV,hwV⟩ := finite_comparison_cut a w
  let α := a.restrict V + w.restrict Vᶜ
  let β := w.restrict V - a.restrict V
  have hα : α ≤ a := by
    calc
      _ ≤ a.restrict V + a.restrict Vᶜ := add_le_add_right hwV _
      _ = _ := Measure.restrict_add_restrict_compl hV
  have hbV : β ≤ b.restrict V := by
    refine Measure.sub_le_of_le_add ?_
    rw [add_comm, ← Measure.restrict_add,hab]
    exact Measure.restrict_mono Subset.rfl hw
  have hβ : β ≤ b := hbV.trans Measure.restrict_le_self
  have hβsum : β + a.restrict V = w.restrict V := Measure.sub_add_cancel_of_le haV
  have hs : α+β = w := by
    change (a.restrict V + w.restrict Vᶜ)+β=w
    rw [show (a.restrict V + w.restrict Vᶜ)+β =
      (β+a.restrict V)+w.restrict Vᶜ by ac_rfl,hβsum,
      Measure.restrict_add_restrict_compl hV]
  obtain ⟨H₁,hH₁,hH₁sub,hH₁eq⟩ :=
    exact_observable_divisibility (large := large) μ h hless (hC.inter hT) α hα
  obtain ⟨H₂,hH₂,hH₂sub,hH₂eq⟩ :=
    exact_observable_divisibility (large := large) μ h hless (hC.diff hT) β hβ
  have hd : Disjoint H₁ H₂ := Set.disjoint_left.2 fun _ hx₁ hx₂ =>
    (hH₂sub hx₂).2 (hH₁sub hx₁).2
  have hHt : (H₁∪H₂)∩T = H₁ := by
    ext x
    constructor
    · rintro ⟨hx,hxT⟩
      exact hx.elim id (fun hx₂ => ((hH₂sub hx₂).2 hxT).elim)
    · intro hx
      exact ⟨Or.inl hx,(hH₁sub hx).2⟩
  refine ⟨H₁∪H₂,hH₁.union hH₂,
    union_subset (hH₁sub.trans inter_subset_left) (hH₂sub.trans sdiff_subset),?_,
    V,hV,?_,?_⟩
  · rw [observable_union (large := large) μ h hd hH₂,hH₁eq,hH₂eq]
    exact hs
  · rw [hHt,hH₁eq]
  · intro L hLC hLeq
    rw [hHt,hH₁eq]
    let d := Obs (L∩T)
    have hda : d≤a :=
      observable_mono (large := large) μ h (Set.inter_subset_inter hLC Subset.rfl)
    have hdw : d≤w :=
      (observable_mono (large := large) μ h (@Set.inter_subset_left X L T)).trans_eq hLeq
    calc
      _ = d.restrict V + d.restrict Vᶜ := (Measure.restrict_add_restrict_compl hV).symm
      _ ≤ _ := add_le_add (Measure.restrict_mono Subset.rfl hda)
        (Measure.restrict_mono Subset.rfl hdw)

#print axioms exact_observable_targeted_slice

/-- The targeted split leaves only one possibly mixed half at each base
value. This is the measurable replacement for choosing fibre sections. -/
theorem exact_observable_pure_sides (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (h : small ≤ large)
    (hless : RelativeAtomless (large := large) μ small)
    {C T : Set X} (hC : @MeasurableSet X large C) (hT : @MeasurableSet X large T)
    (w : Measure (View X small)) (hw : w ≤ observable (large := large) μ h C) :
    ∃ (H : Set X) (V : Set (View X small)), @MeasurableSet X large H ∧ MeasurableSet V ∧ H⊆C ∧
      observable (large := large) μ h H = w ∧
      observable (large := large) μ h (((C \ H)∩T) ∩ (viewMap X small ⁻¹' V)) = 0 ∧
      observable (large := large) μ h ((H \ T) ∩ (viewMap X small ⁻¹' Vᶜ)) = 0 := by
  let Obs := observable (large := large) μ h
  obtain ⟨H,hH,hHC,hHw,V,hV,htrace,_⟩ :=
    exact_observable_targeted_slice (large := large) μ h hless hC hT w hw
  have hpart : Obs (H∩T) + Obs ((C \ H)∩T) = Obs (C∩T) := by
    have hs : (H∩T)⊆C∩T := Set.inter_subset_inter hHC Subset.rfl
    have he : (C∩T) \ (H∩T) = (C \ H)∩T := by
      ext x
      by_cases hx : x∈T <;> simp [hx]
    have hp := observable_diff (large := large) μ h (hC.inter hT) (hH.inter hT) hs
    rw [he] at hp
    exact hp
  have hpart' : Obs (H∩T) + Obs (H \ T) = w := by
    have he : H \ (H∩T) = H \ T := by ext x; by_cases hx : x∈H <;> simp [hx]
    have hp := observable_diff (large := large) μ h hH (hH.inter hT)
      (@Set.inter_subset_left X H T)
    rwa [he,hHw] at hp
  have h1 : (Obs (H∩T)).restrict V = (Obs (C∩T)).restrict V := by
    change (observable (large := large) μ h (H∩T)).restrict V = _
    rw [htrace,Measure.restrict_add,Measure.restrict_restrict_of_subset Subset.rfl,
      Measure.restrict_restrict hV,inter_compl_self,Measure.restrict_empty,add_zero]
  have h2 : (Obs (H∩T)).restrict Vᶜ = w.restrict Vᶜ := by
    change (observable (large := large) μ h (H∩T)).restrict Vᶜ = _
    rw [htrace,Measure.restrict_add,Measure.restrict_restrict hV.compl,
      compl_inter_self,Measure.restrict_empty,zero_add,
      Measure.restrict_restrict_of_subset Subset.rfl]
  let : IsFiniteMeasure w := isFiniteMeasure_of_le _ hw
  refine ⟨H,V,hH,hV,hHC,hHw,?_,?_⟩
  · rw [observable_cut (large := large) μ h _ hV]
    have hb := congrArg (fun η : Measure (View X small) => η.restrict V) hpart
    change (Obs (H∩T)+Obs ((C \ H)∩T)).restrict V = _ at hb
    rw [Measure.restrict_add,h1] at hb
    exact (Measure.add_right_inj _ _ _).mp (hb.trans (add_zero _).symm)
  · rw [observable_cut (large := large) μ h _ hV.compl]
    have hb := congrArg (fun η : Measure (View X small) => η.restrict Vᶜ) hpart'
    change (Obs (H∩T)+Obs (H \ T)).restrict Vᶜ = _ at hb
    rw [Measure.restrict_add,h2] at hb
    exact (Measure.add_right_inj _ _ _).mp (hb.trans (add_zero _).symm)

#print axioms exact_observable_pure_sides

open scoped symmDiff
theorem observable_union_le (μ : @Measure X large) (h : small ≤ large) (A B : Set X) :
    observable (large := large) μ h (A∪B) ≤
      observable (large := large) μ h A + observable (large := large) μ h B := by
  refine Measure.le_iff.mpr fun V hV => ?_
  rw [Measure.add_apply,observable_apply (large := large) μ h _ hV,
    observable_apply (large := large) μ h _ hV,observable_apply (large := large) μ h _ hV,
    Set.inter_union_distrib_left]
  exact measure_union_le _ _

/-- A Boolean readout using only a finite fair refinement on each branch
and tests from the original observable sigma-field. -/
inductive FairReadout (μ : @Measure X large) (h : small ≤ large) :
    ℕ → Set X → Set X → Prop where
  | base (C : Set X) (V : Set (View X small)) (hV : MeasurableSet V) :
      FairReadout μ h 0 C (C∩(viewMap X small ⁻¹' V))
  | gate (n : ℕ) (C H L R : Set X) (V : Set (View X small)) (hV : MeasurableSet V)
      (hH : @MeasurableSet X large H) (hHC : H⊆C)
      (hFair : observable (large := large) μ h H =
        (2:ENNReal)⁻¹ • observable (large := large) μ h C)
      (hL : FairReadout μ h n H L) (hR : FairReadout μ h n (C \ H) R) :
      FairReadout μ h (n+1) C
        (((L∩(viewMap X small ⁻¹' V)) ∪ (H∩(viewMap X small ⁻¹' Vᶜ))) ∪
          (R∩(viewMap X small ⁻¹' Vᶜ)))

theorem observable_half_complement (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (h : small ≤ large)
    {C H : Set X} (hC : @MeasurableSet X large C) (hH : @MeasurableSet X large H)
    (hHC : H⊆C)
    (hEq : observable (large := large) μ h H =
      (2:ENNReal)⁻¹ • observable (large := large) μ h C) :
    observable (large := large) μ h (C \ H) =
      (2:ENNReal)⁻¹ • observable (large := large) μ h C := by
  have hp := observable_diff (large := large) μ h hC hH hHC
  have hf : (2:ENNReal)⁻¹ • observable (large := large) μ h C +
      (2:ENNReal)⁻¹ • observable (large := large) μ h C =
      observable (large := large) μ h C := by
    rw [← add_smul,ENNReal.inv_two_add_inv_two,one_smul]
  exact (Measure.add_right_inj (observable (large := large) μ h H) _ _).mp
    (hp.trans (by rw [hEq,hf]))


theorem fair_readout_patch_error {Z : Type*} {C H T U L R : Set Z}
    (hLH : L⊆H) (hRC : R⊆C \ H) (hHC : H⊆C) :
    ((C∩T)∆(((L∩U)∪(H∩Uᶜ))∪(R∩Uᶜ))) ⊆
      (((((H∩T)∆L)∩U) ∪ ((((C \ H)∩T)∆R)∩Uᶜ)) ∪ (((C \ H)∩T)∩U)) ∪
        ((H \ T)∩Uᶜ) := by
  intro x hx
  have h1 : x∈L → x∈H := fun hxL => hLH hxL
  have h2 : x∈R → x∈C∧x∉H := fun hxR => hRC hxR
  have h3 : x∈H → x∈C := fun hxH => hHC hxH
  simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_symmDiff,Set.mem_sdiff,Set.mem_compl_iff] at hx ⊢

  rcases hx with ⟨⟨hxC,hxT⟩,hnD⟩ | ⟨hxD,hnCT⟩
  · by_cases hxU : x∈U
    · by_cases hxH : x∈H
      · have hnL : x∉L := fun hxL => hnD (Or.inl (Or.inl ⟨hxL,hxU⟩))
        exact Or.inl (Or.inl (Or.inl ⟨Or.inl ⟨⟨hxH,hxT⟩,hnL⟩,hxU⟩))
      · exact Or.inl (Or.inr ⟨⟨⟨hxC,hxH⟩,hxT⟩,hxU⟩)
    · have hnH : x∉H := fun hxH => hnD (Or.inl (Or.inr ⟨hxH,hxU⟩))
      have hnR : x∉R := fun hxR => hnD (Or.inr ⟨hxR,hxU⟩)
      exact Or.inl (Or.inl (Or.inr ⟨Or.inl ⟨⟨⟨hxC,hnH⟩,hxT⟩,hnR⟩,hxU⟩))
  · rcases hxD with (⟨hxL,hxU⟩ | ⟨hxH,hnU⟩) | ⟨hxR,hnU⟩
    · have hxH := h1 hxL
      have hnT : x∉T := fun hxT => hnCT ⟨h3 hxH,hxT⟩
      exact Or.inl (Or.inl (Or.inl ⟨Or.inr ⟨hxL,fun hh => hnT hh.2⟩,hxU⟩))
    · exact Or.inr ⟨⟨hxH,fun hxT => hnCT ⟨h3 hxH,hxT⟩⟩,hnU⟩
    · have hnT : x∉T := fun hxT => hnCT ⟨(h2 hxR).1,hxT⟩
      exact Or.inl (Or.inl (Or.inr ⟨Or.inr ⟨hxR,fun hh => hnT hh.2⟩,hnU⟩))

set_option maxHeartbeats 500000 in
/-- One fair finite binary refinement reads a prescribed physical event
with uniformly small error on all observable cuts. -/
theorem finite_fair_observable_approximation (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (h : small ≤ large)
    (hless : RelativeAtomless (large := large) μ small)
    (n : ℕ) (C T : Set X) (hC : @MeasurableSet X large C) (hT : @MeasurableSet X large T) :
    ∃ D : Set X, @MeasurableSet X large D ∧ D⊆C ∧ FairReadout (large := large) μ h n C D ∧
      observable (large := large) μ h ((C∩T)∆D) ≤
        ((2:ENNReal)⁻¹)^n • observable (large := large) μ h C := by
  classical
  let Obs := observable (large := large) μ h
  induction n generalizing C with
  | zero =>
    refine ⟨∅,@MeasurableSet.empty X large,Set.empty_subset _,?_,?_⟩
    · simpa only [preimage_empty,inter_empty] using
        FairReadout.base (large := large) (μ := μ) (h := h) C ∅ MeasurableSet.empty
    · rw [show (C∩T)∆(∅:Set X) = C∩T by simp, pow_zero,one_smul]
      exact observable_mono (large := large) μ h inter_subset_left
  | succ n ih =>
    let w := (2:ENNReal)⁻¹ • Obs C
    have hle : w≤Obs C := by
      refine Measure.le_iff.mpr fun V _ => ?_
      change ((2:ENNReal)⁻¹ • Obs C) V ≤ _
      rw [Measure.smul_apply,smul_eq_mul]
      exact mul_le_of_le_one_left zero_le ENNReal.one_half_lt_one.le
    obtain ⟨H,V,hH,hV,hHC,hHw,hZ₁,hZ₂⟩ :=
      exact_observable_pure_sides (large := large) μ h hless hC hT w hle
    let J := C \ H
    have hJ : @MeasurableSet X large J := hC.diff hH
    have hJw : observable (large := large) μ h J = w := observable_half_complement (large := large) μ h hC hH hHC hHw
    obtain ⟨L,hL,hLH,pL,eL⟩ := ih H hH
    obtain ⟨R,hR,hRJ,pR,eR⟩ := ih J hJ
    let U := viewMap X small ⁻¹' V
    have hU : @MeasurableSet X large U := viewMap_measurable (large := large) h hV
    let D := ((L∩U) ∪ (H∩Uᶜ)) ∪ (R∩Uᶜ)
    have hD : @MeasurableSet X large D :=
      ((hL.inter hU).union (hH.inter hU.compl)).union (hR.inter hU.compl)
    have hDC : D⊆C := Set.union_subset
      (Set.union_subset (Set.inter_subset_left.trans (hLH.trans hHC))
        (Set.inter_subset_left.trans hHC))
      (Set.inter_subset_left.trans (hRJ.trans sdiff_subset))
    refine ⟨D,hD,hDC,FairReadout.gate (large := large) n C H L R V hV hH hHC hHw pL pR,?_⟩
    let EL := ((H∩T)∆L)∩U
    let ER := ((J∩T)∆R)∩Uᶜ
    let Z₁ := (J∩T)∩U
    let Z₂ := (H \ T)∩Uᶜ
    have hsubset : ((C∩T)∆D) ⊆ ((EL∪ER)∪Z₁)∪Z₂ :=
      fair_readout_patch_error hLH hRJ hHC
    have hLs : Obs EL ≤ ((2:ENNReal)⁻¹)^n • w.restrict V := by
      change observable (large := large) μ h _ ≤ _
      rw [observable_cut (large := large) μ h _ hV,← Measure.restrict_smul,← hHw]
      exact Measure.restrict_mono Subset.rfl eL
    have hRs : Obs ER ≤ ((2:ENNReal)⁻¹)^n • w.restrict Vᶜ := by
      change observable (large := large) μ h ((((J∩T)∆R)∩(viewMap X small ⁻¹' Vᶜ))) ≤ _
      rw [observable_cut (large := large) μ h _ hV.compl,← Measure.restrict_smul,← hJw]
      exact Measure.restrict_mono Subset.rfl eR
    have hELER : Obs (EL∪ER) ≤ ((2:ENNReal)⁻¹)^n • w := by
      calc
        _ ≤ Obs EL + Obs ER := observable_union_le (large := large) μ h _ _
        _ ≤ ((2:ENNReal)⁻¹)^n • w.restrict V +
              ((2:ENNReal)⁻¹)^n • w.restrict Vᶜ := add_le_add hLs hRs
        _ = _ := by rw [← smul_add,Measure.restrict_add_restrict_compl hV]
    have hbad₁ : Obs ((EL∪ER)∪Z₁)≤Obs (EL∪ER) := by
      have hh := observable_union_le (large := large) μ h (EL∪ER) Z₁
      change Obs ((EL∪ER)∪Z₁)≤Obs (EL∪ER)+Obs Z₁ at hh
      rw [show Obs Z₁=0 from hZ₁,add_zero] at hh
      exact hh
    have hbad₂ : Obs (((EL∪ER)∪Z₁)∪Z₂)≤Obs ((EL∪ER)∪Z₁) := by
      have hh := observable_union_le (large := large) μ h ((EL∪ER)∪Z₁) Z₂
      change Obs (((EL∪ER)∪Z₁)∪Z₂)≤Obs ((EL∪ER)∪Z₁)+Obs Z₂ at hh
      rw [show Obs Z₂=0 from hZ₂,add_zero] at hh
      exact hh
    rw [pow_succ,mul_smul]
    exact (observable_mono (large := large) μ h hsubset).trans (hbad₂.trans (hbad₁.trans hELER))

#print axioms finite_fair_observable_approximation

@[instance_reducible] def addObservedEvent (small : MeasurableSpace X) (E : Set X) : MeasurableSpace X :=
  MeasurableSpace.generateFrom ({V : Set X | @MeasurableSet X small V} ∪ {E})

theorem addObservedEvent_le (h : small ≤ large) {E : Set X} (hE : @MeasurableSet X large E) :
    addObservedEvent small E ≤ large := by
  refine MeasurableSpace.generateFrom_le fun V hV => ?_
  rcases hV with hs | he
  · exact h V hs
  · have hEq : V=E := he
    rwa [hEq]

omit large in
/-- After one additional binary observation, every new visible event is
an old visible event separately on each of its two cells. -/
theorem addObservedEvent_trace (small : MeasurableSpace X) (E : Set X)
    {V : Set X} (hV : @MeasurableSet X (addObservedEvent small E) V) :
    ∃ U₀ U₁ : Set X, @MeasurableSet X small U₀ ∧ @MeasurableSet X small U₁ ∧
      V = (E∩U₀)∪(Eᶜ∩U₁) := by
  induction V,hV using MeasurableSpace.generateFrom_induction with
  | hC V hV _ =>
    rcases hV with hs | he
    · refine ⟨V,V,hs,hs,?_⟩
      ext x
      simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff]
      by_cases hx : x∈E <;> simp [hx]
    · have hEq : V=E := he
      exact ⟨Set.univ,∅,@MeasurableSet.univ X small,@MeasurableSet.empty X small,by simp [hEq]⟩
  | empty =>
    exact ⟨∅,∅,@MeasurableSet.empty X small,@MeasurableSet.empty X small,by simp⟩
  | compl V hV ih =>
    obtain ⟨U₀,U₁,h₀,h₁,rfl⟩ := ih
    refine ⟨U₀ᶜ,U₁ᶜ,h₀.compl,h₁.compl,?_⟩
    ext x
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff]
    by_cases hx : x∈E <;> simp [hx]
  | iUnion V hV ih =>
    choose U₀ U₁ h₀ h₁ he using ih
    refine ⟨⋃ n,U₀ n,⋃ n,U₁ n,@MeasurableSet.iUnion _ _ small _ _ h₀,
      @MeasurableSet.iUnion _ _ small _ _ h₁,?_⟩
    simp only [he,Set.inter_iUnion,Set.iUnion_union_distrib]

theorem relativeAtomless_addObservedEvent (μ : @Measure X large)
    (h : small ≤ large) (hless : RelativeAtomless (large := large) μ small)
    {E : Set X} (hE : @MeasurableSet X large E) :
    RelativeAtomless (large := large) μ (addObservedEvent small E) := by
  classical
  intro A hA hpos
  have hp : μ (A∩E) ≠ 0 ∨ μ (A∩Eᶜ) ≠ 0 := by
    by_contra! hz
    have he : (A∩E)∪(A∩Eᶜ)=A := by rw [← inter_union_distrib_left,union_compl_self,inter_univ]
    exact hpos (he ▸ measure_union_null hz.1 hz.2)
  have helper (B R : Set X) (hBR : B⊆A∩R) (hObs : ∀ U : Set X,
      @MeasurableSet X small U → ¬(∀ᵐ x ∂μ, x∈B ↔ x∈(A∩R)∩U))
      (hmatch : ∀ V : Set X, @MeasurableSet X (addObservedEvent small E) V →
        ∃ U : Set X, @MeasurableSet X small U ∧ ∀ x∈R, x∈V ↔ x∈U) :
      ∀ W : Set (View X (addObservedEvent small E)), MeasurableSet W →
        ¬(∀ᵐ x ∂μ, x∈B ↔ x∈ A∩(viewMap X (addObservedEvent small E) ⁻¹' W)) := by
    intro W hW hEq
    obtain ⟨U,hU,hUiff⟩ := hmatch _ (viewMap_measurable
      (large := addObservedEvent small E) (le_rfl : addObservedEvent small E ≤ _) hW)
    apply hObs U hU
    filter_upwards [hEq] with x hx
    constructor
    · intro hxB
      exact ⟨hBR hxB,(hUiff x (hBR hxB).2).mp (hx.mp hxB).2⟩
    · rintro ⟨⟨hxA,hxR⟩,hxU⟩
      exact hx.mpr ⟨hxA,(hUiff x hxR).mpr hxU⟩
  have transport (B R : Set X) (hs : ∀ V : Set (View X small),
      MeasurableSet V → ¬ (∀ᵐ x ∂μ, x∈B ↔ x∈(A∩R)∩(viewMap X small ⁻¹' V))) :
      ∀ U : Set X, @MeasurableSet X small U → ¬(∀ᵐ x ∂μ, x∈B ↔ x∈(A∩R)∩U) := by
    intro U hU
    obtain ⟨V,hV,hr⟩ := view_covers_observable (large := large) h hU
    simpa only [hr] using hs V hV
  rcases hp with h₀ | h₁
  · obtain ⟨B,hB,hBE,hbad⟩ := hless (A∩E) (hA.inter hE) h₀
    refine ⟨B,hB,hBE.trans inter_subset_left,helper B E hBE (transport B E hbad) ?_⟩
    intro V hV
    obtain ⟨U₀,U₁,hU₀,_,rfl⟩ := addObservedEvent_trace small E hV
    exact ⟨U₀,hU₀,fun x hx => by simp [hx]⟩
  · obtain ⟨B,hB,hBE,hbad⟩ := hless (A∩Eᶜ) (hA.inter hE.compl) h₁
    refine ⟨B,hB,hBE.trans inter_subset_left,helper B Eᶜ hBE (transport B Eᶜ hbad) ?_⟩
    intro V hV
    obtain ⟨U₀,U₁,_,hU₁,rfl⟩ := addObservedEvent_trace small E hV
    have hn (x : X) (hx : x∈Eᶜ) : x∉E := hx
    exact ⟨U₁,hU₁,fun x hx => by simp [hn x hx]⟩

#print axioms relativeAtomless_addObservedEvent


@[instance_reducible] def finiteObservedExtension (small : MeasurableSpace X)
    (E : List (Set X)) : MeasurableSpace X :=
  List.foldl addObservedEvent small E

theorem finiteObservedExtension_preserves_atomless (μ : @Measure X large)
    (h : small ≤ large) (hless : RelativeAtomless (large := large) μ small)
    (E : List (Set X)) (hE : ∀ A∈E, @MeasurableSet X large A) :
    finiteObservedExtension small E ≤ large ∧
      RelativeAtomless (large := large) μ (finiteObservedExtension small E) := by
  induction E generalizing small with
  | nil => exact ⟨h,hless⟩
  | cons A E ih =>
    have hA : @MeasurableSet X large A := hE A (List.mem_cons_self ..)
    have hnew : addObservedEvent small A ≤ large := addObservedEvent_le (large := large) h hA
    exact ih hnew (relativeAtomless_addObservedEvent (large := large) μ h hless hA)
      (fun B hB => hE B (List.mem_cons_of_mem A hB))

#print axioms finiteObservedExtension_preserves_atomless

theorem FairReadout.output_subset (μ : @Measure X large) (h : small ≤ large)
    {n : ℕ} {C D : Set X} (a : FairReadout (large := large) μ h n C D) : D⊆C := by
  induction a with
  | base C V hV => exact inter_subset_left
  | gate n C H L R V hV hH hHC hFair hL hR ihL ihR =>
    exact Set.union_subset
      (Set.union_subset (Set.inter_subset_left.trans (ihL.trans hHC)) (Set.inter_subset_left.trans hHC))
      (Set.inter_subset_left.trans (ihR.trans sdiff_subset))

set_option maxHeartbeats 800000 in
/-- A fair readout is a single actual measurable finite word and a table
of observable predicates, one for each word. -/
theorem FairReadout.physical_word (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (h : small ≤ large)
    {n : ℕ} {C D : Set X} (a : FairReadout (large := large) μ h n C D)
    (hC : @MeasurableSet X large C) :
    ∃ read : X→(Fin n→Bool), @Measurable X (Fin n→Bool) large _ read ∧
      (∀ w, observable (large := large) μ h (C∩{x | read x=w}) =
        ((2:ENNReal)⁻¹)^n • observable (large := large) μ h C) ∧
      (∀ w, ∃ V : Set (View X small), MeasurableSet V ∧
        D∩(C∩{x | read x=w}) = (C∩{x | read x=w})∩(viewMap X small ⁻¹' V)) := by
  classical
  induction a with
  | base C V hV =>
    let read : X→(Fin 0→Bool) := fun _ _ => false
    have hEq (w : Fin 0→Bool) : {x | read x=w} = Set.univ := by
      ext
      exact iff_true_intro (Subsingleton.elim _ _)
    refine ⟨read,measurable_const,?_,?_⟩
    · intro w
      rw [hEq,inter_univ,pow_zero,one_smul]
    · intro w
      exact ⟨V,hV,by rw [hEq,inter_univ]; ext x; simp only [Set.mem_inter_iff]; tauto⟩
  | gate n C H L R V hV hH hHC hFair hL hR ihL ihR =>
    obtain ⟨f,hf,fp,frel⟩ := ihL hH
    obtain ⟨g,hg,gp,grel⟩ := ihR (hC.diff hH)
    have hLH := FairReadout.output_subset (large := large) μ h hL
    have hRJ := FairReadout.output_subset (large := large) μ h hR
    let F : X→Fin (n+1)→Bool := fun x => Fin.cons true (f x)
    let G : X→Fin (n+1)→Bool := fun x => Fin.cons false (g x)
    let read : X→Fin (n+1)→Bool := fun x => if x∈H then F x else G x
    have hF : @Measurable X (Fin (n+1)→Bool) large _ F := by
      refine (@measurable_pi_iff _ _ _ large _ F).mpr fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · exact measurable_const
      · simpa only [F,Fin.cons_succ,Function.comp_def] using (measurable_pi_apply j).comp hf
    have hG : @Measurable X (Fin (n+1)→Bool) large _ G := by
      refine (@measurable_pi_iff _ _ _ large _ G).mpr fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · exact measurable_const
      · simpa only [G,Fin.cons_succ,Function.comp_def] using (measurable_pi_apply j).comp hg
    have hr : @Measurable X (Fin (n+1)→Bool) large _ read := Measurable.ite hH hF hG
    have ht (s : Fin n→Bool) : C∩{x | read x=Fin.cons true s} = H∩{x | f x=s} := by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_ofPred_eq]
      by_cases hx : x∈H
      · simp only [read,ite_eq_left hx,F,Fin.cons_inj,true_and,hx]
        exact ⟨And.right, (fun hh => ⟨hHC hx,hh⟩)⟩
      · simp [read, hx,G,Fin.cons_inj]
    have hh (s : Fin n→Bool) : C∩{x | read x=Fin.cons false s} = (C \ H)∩{x | g x=s} := by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_sdiff]
      by_cases hx : x∈H <;> simp [read,hx,F,G,Fin.cons_inj]
    have hj : observable (large := large) μ h (C \ H) =
      (2:ENNReal)⁻¹ • observable (large := large) μ h C :=
      observable_half_complement (large := large) μ h hC hH hHC hFair
    refine ⟨read,hr,?_,?_⟩
    · intro w
      refine Fin.consCases (fun b s => ?_) w
      cases b
      · rw [hh,gp,hj,pow_succ,mul_smul]
      · rw [ht,fp,hFair,pow_succ,mul_smul]
    · intro w
      refine Fin.consCases (fun b s => ?_) w
      cases b
      · rw [hh]
        obtain ⟨W,hW,hW_eq⟩ := grel s
        refine ⟨W∩Vᶜ,hW.inter hV.compl,?_⟩
        ext x
        simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_sdiff,Set.mem_preimage,
          Set.mem_ofPred_eq,Set.mem_compl_iff]
        have hx := Set.ext_iff.mp hW_eq x
        simp only [Set.mem_inter_iff,Set.mem_sdiff,Set.mem_ofPred_eq,Set.mem_preimage] at hx
        by_cases hxH : x∈H
        · simp [hxH]
        · have hnL : x∉L := fun hxL => hxH (hLH hxL)
          by_cases hxV : viewMap X small x∈V <;> simp_all
      · rw [ht]
        obtain ⟨W,hW,hW_eq⟩ := frel s
        refine ⟨(W∩V)∪Vᶜ,(hW.inter hV).union hV.compl,?_⟩
        ext x
        simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_preimage,
          Set.mem_ofPred_eq,Set.mem_compl_iff]
        have hx := Set.ext_iff.mp hW_eq x
        simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_preimage] at hx
        by_cases hxH : x∈H <;> by_cases hxV : viewMap X small x∈V <;> simp_all

#print axioms FairReadout.physical_word


/-- Finite fair generation of one event up to a controlled observable
error: the approximation is an actual lookup from the physical fair word
and one observable test for each word. -/
theorem approximate_by_physical_fair_word (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (h : small ≤ large)
    (hless : RelativeAtomless (large := large) μ small)
    (n : ℕ) (C T : Set X) (hC : @MeasurableSet X large C) (hT : @MeasurableSet X large T) :
    ∃ (read : X→(Fin n→Bool)) (V : (Fin n→Bool)→Set (View X small)) (D : Set X),
      @Measurable X (Fin n→Bool) large _ read ∧ (∀ w, MeasurableSet (V w)) ∧
      @MeasurableSet X large D ∧ D⊆C ∧
      (∀ x∈C, x∈D ↔ viewMap X small x∈V (read x)) ∧
      (∀ w, observable (large := large) μ h (C∩{x | read x=w}) =
        ((2:ENNReal)⁻¹)^n • observable (large := large) μ h C) ∧
      observable (large := large) μ h ((C∩T)∆D) ≤
        ((2:ENNReal)⁻¹)^n • observable (large := large) μ h C := by
  classical
  obtain ⟨D,hD,hDC,hF,herror⟩ :=
    finite_fair_observable_approximation (large := large) μ h hless n C T hC hT
  obtain ⟨read,hread,hlaw,hBank⟩ := FairReadout.physical_word (large := large) μ h hF hC
  choose V hV hVEq using hBank
  refine ⟨read,V,D,hread,hV,hD,hDC,?_,hlaw,herror⟩
  intro x hx
  have he := Set.ext_iff.mp (hVEq (read x)) x
  simpa only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq,eq_self,
    and_true,true_and,hx] using he

#print axioms approximate_by_physical_fair_word

omit large in
theorem addObservedEvent_base_le (small : MeasurableSpace X) (E : Set X) :
    small ≤ addObservedEvent small E := by
  intro A hA
  exact MeasurableSpace.measurableSet_generateFrom (Or.inl hA)

omit large in
theorem addObservedEvent_measurable (small : MeasurableSpace X) (E : Set X) :
    @MeasurableSet X (addObservedEvent small E) E :=
  MeasurableSpace.measurableSet_generateFrom (Or.inr rfl)

omit large in
theorem finiteObservedExtension_trace (small : MeasurableSpace X) (E : List (Set X)) :
    small ≤ finiteObservedExtension small E ∧
      ∀ A∈E, @MeasurableSet X (finiteObservedExtension small E) A := by
  induction E generalizing small with
  | nil => exact ⟨le_rfl,by simp⟩
  | cons A E ih =>
    obtain ⟨h1,h2⟩ := ih (addObservedEvent small A)
    refine ⟨(addObservedEvent_base_le small A).trans h1,?_⟩
    intro B hB
    rcases List.mem_cons.mp hB with heq | hm
    · subst B
      exact h1 A (addObservedEvent_measurable small A)
    · exact h2 B hm

omit large in
theorem finiteObservedExtension_measurable_word (small : MeasurableSpace X)
    {n : ℕ} (read : X→Fin n→Bool) :
    @Measurable X (Fin n→Bool)
      (finiteObservedExtension small (List.ofFn fun i => {x | read x i = true})) _ read := by
  let m := finiteObservedExtension small (List.ofFn fun i => {x | read x i = true})
  change @Measurable X (Fin n→Bool) m _ read
  refine (@measurable_pi_iff _ _ _ m _ read).mpr fun i => ?_
  have hE : @MeasurableSet X m {x | read x i=true} :=
    (finiteObservedExtension_trace small _).2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hbit : @Measurable X Bool m _ (fun x => if read x i=true then true else false) :=
    Measurable.ite hE (show @Measurable X Bool m _ (fun _ => true) from measurable_const)
      (show @Measurable X Bool m _ (fun _ => false) from measurable_const)
  convert hbit using 1
  ext x
  cases read x i <;> simp

omit large in
theorem finiteObservedExtension_measurable_lookup (small : MeasurableSpace X)
    {n : ℕ} (read : X→Fin n→Bool) (V : (Fin n→Bool)→Set (View X small))
    (hV : ∀ w, MeasurableSet (V w)) :
    @MeasurableSet X (finiteObservedExtension small (List.ofFn fun i => {x | read x i = true}))
      {x | viewMap X small x∈V (read x)} := by
  let m := finiteObservedExtension small (List.ofFn fun i => {x | read x i = true})
  change @MeasurableSet X m _
  have hle : small≤m := (finiteObservedExtension_trace small _).1
  have hh : @Measurable X (Fin n→Bool) m _ read := finiteObservedExtension_measurable_word small read
  have he : {x | viewMap X small x∈V (read x)} =
      ⋃ w, (read ⁻¹' {w})∩(viewMap X small ⁻¹' V w) := by
    ext x
    simp only [Set.mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff]
    exact ⟨fun hx => ⟨read x,rfl,hx⟩,fun ⟨w,heq,hx⟩ => heq.symm ▸ hx⟩
  rw [he]
  refine @MeasurableSet.iUnion _ _ m _ _ fun w => ?_
  exact (hh (measurableSet_singleton w)).inter (viewMap_measurable (large := m) hle (hV w))

#print axioms finiteObservedExtension_measurable_lookup

/-- A stage of actual generation of the observation sigma-field. -/
structure ObservableStage (μ : @Measure X large) where
  field : MeasurableSpace X
  below : field≤large
  atomless : RelativeAtomless (large := large) μ field

def wordObservations {n : ℕ} (read : X→Fin n→Bool) : List (Set X) :=
  List.ofFn fun i => {x | read x i=true}

/-- A physical block of fair bits, its exact law on the previous observable
sigma-field, and the trace of a designated event after adjoining those bits. -/
structure ObservableFairBlock (μ : @Measure X large) (S : ObservableStage (large := large) μ)
    (n : ℕ) (T : Set X) where
  read : X→Fin n→Bool
  measurable : @Measurable X (Fin n→Bool) large _ read
  D : Set X
  realized : @MeasurableSet X (finiteObservedExtension (ObservableStage.field (large := large) S) (wordObservations read)) D
  law : ∀ w, observable (large := large) μ (ObservableStage.below (large := large) S) {x | read x=w} =
    ((2:ENNReal)⁻¹)^n • observable (large := large) μ (ObservableStage.below (large := large) S) univ
  error : observable (large := large) μ (ObservableStage.below (large := large) S) (T∆D) ≤
    ((2:ENNReal)⁻¹)^n • observable (large := large) μ (ObservableStage.below (large := large) S) univ

theorem ObservableFairBlock.bit_events_measurable (μ : @Measure X large)
    {S : ObservableStage (large := large) μ} {n : ℕ} {T : Set X}
    (B : ObservableFairBlock (large := large) μ S n T) :
    ∀ A∈wordObservations (ObservableFairBlock.read (large := large) B), @MeasurableSet X large A := by
  intro A hA
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
  have hb : @Measurable X Bool large _ (fun x => (ObservableFairBlock.read (large := large) B) x i) :=
    (@measurable_pi_iff _ _ _ large _ (ObservableFairBlock.read (large := large) B)).mp (ObservableFairBlock.measurable (large := large) B) i
  exact hb (measurableSet_singleton true)

def ObservableFairBlock.next (μ : @Measure X large)
    {S : ObservableStage (large := large) μ} {n : ℕ} {T : Set X}
    (B : ObservableFairBlock (large := large) μ S n T) :
    ObservableStage (large := large) μ := by
  have hgen := finiteObservedExtension_preserves_atomless (large := large)
    μ (ObservableStage.below (large := large) S) (ObservableStage.atomless (large := large) S)
    _ (ObservableFairBlock.bit_events_measurable (large := large) μ B)
  exact ObservableStage.mk (large := large) (μ := μ) _ hgen.1 hgen.2

theorem exists_observable_fair_block (μ : @Measure X large) [@IsFiniteMeasure X large μ]
    (S : ObservableStage (large := large) μ)
    (n : ℕ) (T : Set X) (hT : @MeasurableSet X large T) :
    Nonempty (ObservableFairBlock (large := large) μ S n T) := by
  obtain ⟨read,V,D,hr,hV,_,_,hdec,hlaw,herror⟩ :=
    approximate_by_physical_fair_word (large := large) μ (ObservableStage.below (large := large) S) (ObservableStage.atomless (large := large) S)
      n univ T (@MeasurableSet.univ X large) hT
  have hD : D={x | viewMap X (ObservableStage.field (large := large) S) x∈V (read x)} := by
    ext x
    exact hdec x trivial
  refine ⟨⟨read,hr,D,?_,?_,?_⟩⟩
  · rw [hD]
    exact finiteObservedExtension_measurable_lookup (ObservableStage.field (large := large) S) read V hV
  · intro w
    simpa only [univ_inter] using hlaw w
  · simpa only [univ_inter] using herror

/-- Iterate actual finite-word extensions on any sequence of requests,
with the next block fair over the whole current observable field and
geometric error bounds for the chosen events. -/
theorem exists_countable_observable_fair_blocks (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (S₀ : ObservableStage (large := large) μ)
    (T : ℕ→Set X) (hT : ∀ n, @MeasurableSet X large (T n)) :
    ∃ (S : ℕ→ObservableStage (large := large) μ)
      (B : (n : ℕ)→ObservableFairBlock (large := large) μ (S n) (n+1) (T n)),
      S 0=S₀ ∧ ∀ n, S (n+1)=ObservableFairBlock.next (large := large) μ (B n) := by
  let next (n : ℕ) (S : ObservableStage (large := large) μ) :=
    Classical.choice (exists_observable_fair_block (large := large) μ S (n+1) (T n) (hT n))
  let S : ℕ→ObservableStage (large := large) μ := fun n =>
    Nat.rec S₀ (fun j old => ObservableFairBlock.next (large := large) μ (next j old)) n
  exact ⟨S,fun n => next n (S n),rfl,fun n => rfl⟩

#print axioms exists_countable_observable_fair_blocks

/-- Every requested countable event bank belongs modulo null to one
increasing fair extension. This retains the actual finite-word blocks,
not just a countable approximation chosen separately for each event. -/
theorem countable_events_recovered_by_fair_blocks (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (S₀ : ObservableStage (large := large) μ)
    (T : ℕ→Set X) (hT : ∀ n, @MeasurableSet X large (T n)) :
    ∃ (S : ℕ→ObservableStage (large := large) μ)
      (B : (n : ℕ)→ObservableFairBlock (large := large) μ (S n) (n+1) (T n.unpair.1)),
      S 0=S₀ ∧ (∀ n, S (n+1)=ObservableFairBlock.next (large := large) μ (B n)) ∧
      ∀ i, ∃ D : Set X,
        @MeasurableSet X (⨆ n, ObservableStage.field (large := large) (S n)) D ∧
        (∀ᵐ x ∂μ, x∈D ↔ x∈T i) := by
  classical
  obtain ⟨S,B,hstart,hnext⟩ :=
    exists_countable_observable_fair_blocks (large := large) μ S₀ (fun n => T n.unpair.1)
      (fun n => hT n.unpair.1)
  refine ⟨S,B,hstart,hnext,fun i => ?_⟩
  let M := ⨆ n, ObservableStage.field (large := large) (S n)
  let D (j : ℕ) : Set X := ObservableFairBlock.D (large := large) (B (Nat.pair i j))
  have hD (j : ℕ) : @MeasurableSet X M (D j) := by
    let a := Nat.pair i j
    have hL : ObservableStage.field (large := large) (S (a+1)) ≤ M :=
      le_iSup (fun n : ℕ => ObservableStage.field (large := large) (S n)) (a+1)
    apply hL (D j)
    rw [hnext a]
    exact ObservableFairBlock.realized (large := large) (B a)
  have hmass (j : ℕ) : μ (T i∆D j) ≤ ((2:ENNReal)⁻¹)^j * μ univ := by
    let a := Nat.pair i j
    let Sa := S a
    have he := Measure.le_iff.mp (ObservableFairBlock.error (large := large) (B a))
      Set.univ MeasurableSet.univ
    change observable (large := large) μ (ObservableStage.below (large := large) Sa)
      (T a.unpair.1∆D j) univ ≤ _ at he
    rw [Measure.smul_apply,smul_eq_mul,observable_total (large := large) μ _ _,
      observable_total (large := large) μ _ _] at he
    have hindex : a.unpair.1=i := by simp [a]
    rw [hindex] at he
    have hpow : ((2:ENNReal)⁻¹)^(a+1) ≤ ((2:ENNReal)⁻¹)^j :=
      pow_le_pow_of_le_one bot_le ENNReal.one_half_lt_one.le
        ((Nat.right_le_pair i j).trans (Nat.le_succ _))
    exact he.trans (mul_le_mul_left hpow _)
  have hsum : (∑' j, μ (T i∆D j)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hmass)
    rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ univ)
  let Dlim : Set X := ⋃ N : ℕ, ⋂ j : ℕ, D (N+j)
  refine ⟨Dlim,@MeasurableSet.iUnion _ _ M _ _
    (fun N => @MeasurableSet.iInter _ _ M _ _ (fun j => hD (N+j))),?_⟩
  have havoid : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x∉T i∆D j := ae_eventually_notMem hsum
  filter_upwards [havoid] with x hx
  obtain ⟨N,hN⟩ := eventually_atTop.1 hx
  have hEq (j : ℕ) (hj : N≤j) : x∈D j ↔ x∈T i := by
    have hh := hN j hj
    simp only [Set.mem_symmDiff] at hh
    tauto
  change x∈(⋃ N : ℕ, ⋂ j : ℕ, D (N+j)) ↔ x∈T i
  simp only [Set.mem_iUnion,Set.mem_iInter]
  constructor
  · rintro ⟨a,ha⟩
    exact (hEq (a+N) (Nat.le_add_left _ _)).mp (ha N)
  · intro hxi
    exact ⟨N,fun j => (hEq (N+j) (Nat.le_add_right _ _)).mpr hxi⟩

#print axioms countable_events_recovered_by_fair_blocks

/-- Turn the exact law on the abstract observable copy back into an
identity on each actual event in the preceding sigma-field. -/
theorem ObservableFairBlock.law_on_event (μ : @Measure X large)
    {S : ObservableStage (large := large) μ} {n : ℕ} {T : Set X}
    (B : ObservableFairBlock (large := large) μ S n T)
    (U : Set X) (hU : @MeasurableSet X (ObservableStage.field (large := large) S) U)
    (w : Fin n→Bool) :
    μ (U∩{x | ObservableFairBlock.read (large := large) B x=w}) =
      ((2:ENNReal)⁻¹)^n * μ U := by
  let hs := ObservableStage.below (large := large) S
  obtain ⟨V,hV,hUV⟩ := view_covers_observable (large := large) hs hU
  have he := congrArg (fun ν : Measure (View X (ObservableStage.field (large := large) S)) => ν V)
    (ObservableFairBlock.law (large := large) B w)
  change observable (large := large) μ hs _ V =
    (((2:ENNReal)⁻¹)^n • observable (large := large) μ hs univ) V at he
  simpa only [observable_apply (large := large) μ hs _ hV,Measure.smul_apply,
    smul_eq_mul,inter_univ,hUV] using he

/-- All actual words in consecutive blocks have product probabilities on
every original observable event. No asymptotic or distributional proxy
is used in the coupling between old and new finite histories. -/
theorem observable_fair_prefix_product (μ : @Measure X large)
    (S : ℕ→ObservableStage (large := large) μ) (T : ℕ→Set X)
    (B : (n : ℕ)→ObservableFairBlock (large := large) μ (S n) (n+1) (T n))
    (hnext : ∀ n, S (n+1)=ObservableFairBlock.next (large := large) μ (B n))
    (w : (n : ℕ)→Fin (n+1)→Bool)
    (U : Set X) (hU : @MeasurableSet X (ObservableStage.field (large := large) (S 0)) U) :
    ∀ n,
      @MeasurableSet X (ObservableStage.field (large := large) (S n))
        (Nat.rec U (fun j P => P∩{x | ObservableFairBlock.read (large := large) (B j) x=w j}) n) ∧
      μ (Nat.rec U (fun j P => P∩{x | ObservableFairBlock.read (large := large) (B j) x=w j}) n) =
        (∏ j ∈ Finset.range n, ((2:ENNReal)⁻¹)^(j+1)) * μ U := by
  intro n
  induction n with
  | zero => exact ⟨hU,by simp⟩
  | succ n ih =>
    let P : Set X := Nat.rec U (fun j P => P∩{x | ObservableFairBlock.read (large := large) (B j) x=w j}) n
    let W : Set X := {x | ObservableFairBlock.read (large := large) (B n) x=w n}
    change @MeasurableSet X (ObservableStage.field (large := large) (S (n+1))) (P∩W) ∧
      μ (P∩W) = _
    have hP : @MeasurableSet X (ObservableStage.field (large := large) (S n)) P := ih.1
    have hmeas : @MeasurableSet X
        (ObservableStage.field (large := large) (ObservableFairBlock.next (large := large) μ (B n))) (P∩W) := by
      let field := ObservableStage.field (large := large) (S n)
      let r := ObservableFairBlock.read (large := large) (B n)
      change @MeasurableSet X (finiteObservedExtension field (wordObservations r)) (P∩W)
      have h1 := (finiteObservedExtension_trace field (wordObservations r)).1 P hP
      have h2 := finiteObservedExtension_measurable_word field r (measurableSet_singleton (w n))
      exact h1.inter h2
    refine ⟨hnext n ▸ hmeas,?_⟩
    rw [ObservableFairBlock.law_on_event (large := large) μ (B n) P hP (w n)]
    rw [show μ P = _ from ih.2,Finset.prod_range_succ]
    ac_rfl

#print axioms observable_fair_prefix_product

omit large in
theorem finiteObservedExtension_le_of_events (small target : MeasurableSpace X)
    (hle : small ≤ target) (E : List (Set X))
    (hE : ∀ A∈E, @MeasurableSet X target A) :
    finiteObservedExtension small E ≤ target := by
  induction E generalizing small with
  | nil => exact hle
  | cons A E ih =>
    exact ih (addObservedEvent small A) (addObservedEvent_le (large := target) hle (hE A (List.mem_cons_self ..)))
      (fun B hB => hE B (List.mem_cons_of_mem A hB))

set_option maxHeartbeats 800000 in
/-- A single physical countable word recovers a generating event bank
over the original base modulo null, with the full exact finite-prefix
product law. The conclusion speaks about the actual pullback of the tape,
not merely a sequence of independently chosen approximants. -/
theorem countable_relative_fair_representation (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (hsmall : small ≤ large)
    (hless : RelativeAtomless (large := large) μ small)
    (T : ℕ→Set X) (hT : ∀ n, @MeasurableSet X large (T n))
    (hgen : ∀ A : Set X, @MeasurableSet X large A →
      ∃ C : Set X, @MeasurableSet X (MeasurableSpace.generateFrom
        ({A : Set X | @MeasurableSet X small A} ∪ Set.range T)) C ∧
        (∀ᵐ x ∂μ, x∈C ↔ x∈A)) :
    ∃ read : X→((n : ℕ)→Fin (n+1)→Bool),
      @Measurable X ((n : ℕ)→Fin (n+1)→Bool) large _ read ∧
      (∀ (U : Set X), @MeasurableSet X small U →
        ∀ (w : (j : ℕ)→Fin (j+1)→Bool) (n : ℕ),
          μ (Nat.rec U (fun j P => P∩{x | read x j=w j}) n) =
          (∏ j ∈ Finset.range n, ((2:ENNReal)⁻¹)^(j+1)) * μ U) ∧
      ∀ A : Set X, @MeasurableSet X large A →
        ∃ W : Set (View X small × ((n : ℕ)→Fin (n+1)→Bool)), MeasurableSet W ∧
          ∀ᵐ x ∂μ, (viewMap X small x,read x)∈W ↔ x∈A := by
  classical
  let start : ObservableStage (large := large) μ :=
    ObservableStage.mk (large := large) (μ := μ) small hsmall hless
  obtain ⟨S,B,hS₀,hnext,hreads⟩ :=
    countable_events_recovered_by_fair_blocks (large := large) μ start T hT
  let read : X→((n : ℕ)→Fin (n+1)→Bool) := fun x n =>
    ObservableFairBlock.read (large := large) (B n) x
  have hr : @Measurable X ((n : ℕ)→Fin (n+1)→Bool) large _ read :=
    (@measurable_pi_iff _ _ _ large _ read).mpr
      (fun n => ObservableFairBlock.measurable (large := large) (B n))
  let Y := View X small × ((n : ℕ)→Fin (n+1)→Bool)
  let F : X→Y := fun x => (viewMap X small x,read x)
  let M := (inferInstance : MeasurableSpace Y).comap F
  have hbase : small≤M := by
    intro A hA
    obtain ⟨V,hV,he⟩ := view_covers_observable (large := large) hsmall hA
    exact ⟨Prod.fst ⁻¹' V,measurable_fst hV,he⟩
  have hstep (j : ℕ) : ObservableStage.field (large := large) (S j) ≤ M := by
    induction j with
    | zero => rw [hS₀]; exact hbase
    | succ j ih =>
      rw [hnext j]
      change finiteObservedExtension (ObservableStage.field (large := large) (S j))
        (wordObservations (ObservableFairBlock.read (large := large) (B j))) ≤ M
      apply finiteObservedExtension_le_of_events _ _ ih
      intro A hA
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
      refine ⟨{y : Y | y.2 j i=true},?_,rfl⟩
      have hv : Measurable (fun y : Y => y.2 j i) :=
        (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)
      exact hv (measurableSet_singleton true)
  have hM : (⨆ n, ObservableStage.field (large := large) (S n)) ≤ M := iSup_le hstep
  refine ⟨read,hr,?_,?_⟩
  · intro U hU w n
    have h0 : @MeasurableSet X (ObservableStage.field (large := large) (S 0)) U := by
      rw [hS₀]
      exact hU
    exact (observable_fair_prefix_product (large := large) μ S _ B hnext w U h0 n).2
  · have generated : ∀ A : Set X, @MeasurableSet X (MeasurableSpace.generateFrom
        ({A : Set X | @MeasurableSet X small A} ∪ Set.range T)) A →
        ∃ W : Set Y, MeasurableSet W ∧ (∀ᵐ x ∂μ, F x∈W ↔ x∈A) := by
      intro A hp
      induction A,hp using MeasurableSpace.generateFrom_induction with
      | hC A hA _ =>
        rcases hA with hA | ⟨i,rfl⟩
        · obtain ⟨V,hV,rfl⟩ := hbase A hA
          exact ⟨V,hV,ae_of_all _ fun _ => Iff.rfl⟩
        · obtain ⟨D,hD,hEq⟩ := hreads i
          obtain ⟨V,hV,rfl⟩ := hM D hD
          exact ⟨V,hV,hEq⟩
      | empty => exact ⟨∅,MeasurableSet.empty,ae_of_all _ fun _ => Iff.rfl⟩
      | compl A hA ih =>
        obtain ⟨W,hW,hEq⟩ := ih
        exact ⟨Wᶜ,hW.compl,hEq.mono fun _ hx => not_congr hx⟩
      | iUnion A hA ih =>
        choose W hW hEq using ih
        have hall : ∀ᵐ x ∂μ, ∀ n, F x∈W n ↔ x∈A n := ae_all_iff.2 hEq
        refine ⟨⋃ n,W n,MeasurableSet.iUnion hW,?_⟩
        filter_upwards [hall] with x hx
        simpa only [Set.mem_iUnion] using exists_congr hx
    intro A hA
    obtain ⟨C,hC,hEq⟩ := hgen A hA
    obtain ⟨W,hW,hRead⟩ := generated C hC
    refine ⟨W,hW,?_⟩
    filter_upwards [hRead,hEq] with x e₁ e₂
    exact e₁.trans e₂

#print axioms countable_relative_fair_representation

/-- Finite words of successively increasing lengths, equivalent as a tape
to countably many individual bits. -/
abbrev FairTape := (j : ℕ)→Fin (j+1)→Bool

def fairPrefix (n : ℕ) (w : FairTape) : Set FairTape :=
  {s | ∀ j<n, s j=w j}

def fairPrefixFamily : Set (Set FairTape) := {A | A=∅ ∨ ∃ n w, A=fairPrefix n w}

theorem measurable_fairPrefix (n : ℕ) (w : FairTape) : MeasurableSet (fairPrefix n w) := by
  have he : fairPrefix n w = ⋂ j : Fin n, (fun s : FairTape => s j) ⁻¹' {w j} := by
    ext s
    constructor
    · intro hs
      exact Set.mem_iInter.mpr fun j => hs j j.isLt
    · intro hs j hj
      exact Set.mem_iInter.mp hs ⟨j,hj⟩
  rw [he]
  exact MeasurableSet.iInter fun j => measurable_pi_apply (j:ℕ) (measurableSet_singleton _)

theorem fairPrefixFamily_pi : IsPiSystem fairPrefixFamily := by
  intro U hU V hV hne
  rcases hU with rfl | ⟨n,w,rfl⟩
  · exact Or.inl (by simp)
  rcases hV with rfl | ⟨m,u,rfl⟩
  · exact Or.inl (by simp)
  have core {n m : ℕ} {w u : FairTape} (hmn : n≤m) (h : (fairPrefix n w∩fairPrefix m u).Nonempty) :
      fairPrefix m u⊆fairPrefix n w := by
    obtain ⟨s,hsw,hsu⟩ := h
    intro t htu j hj
    have hm : j<m := hj.trans_le hmn
    exact (htu j hm).trans ((hsu j hm).symm.trans (hsw j hj))
  rcases le_total n m with hnm | hmn
  · exact Or.inr ⟨m,u,inter_eq_right.mpr (core hnm hne)⟩
  · exact Or.inr ⟨n,w,inter_eq_left.mpr (core hmn (by rwa [inter_comm]))⟩

theorem fairPrefixFamily_generates :
    (inferInstance : MeasurableSpace FairTape) = MeasurableSpace.generateFrom fairPrefixFamily := by
  classical
  let M := MeasurableSpace.generateFrom fairPrefixFamily
  apply le_antisymm
  · have hy : @Measurable FairTape FairTape M MeasurableSpace.pi id := by
      refine (@measurable_pi_iff _ _ _ M _ id).mpr fun j => ?_
      intro A _
      let P := (i : Fin (j+1))→Fin (i.1+1)→Bool
      let expand (p : P) : FairTape :=
        fun i => if h : i<j+1 then p ⟨i,h⟩ else fun _ => false
      let C (p : P) := if p ⟨j,Nat.lt_succ_self _⟩∈A then fairPrefix (j+1) (expand p) else ∅
      have he : (fun z : FairTape => id z j) ⁻¹' A = ⋃ p : P, C p := by
        ext s
        constructor
        · intro hs
          let p : P := fun i => s i
          apply Set.mem_iUnion.mpr
          refine ⟨p,?_⟩
          have hs' : p ⟨j,Nat.lt_succ_self _⟩∈A := hs
          rw [show C p = fairPrefix (j+1) (expand p) by simp [C,hs']]
          intro i hi
          simp only [expand,dite_eq_left hi,p]
        · intro hs
          obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hs
          by_cases ht : p ⟨j,Nat.lt_succ_self _⟩∈A
          · have hp' : s∈fairPrefix (j+1) (expand p) := by simpa [C,ht] using hp
            change s j∈A
            have hPred := hp' j (Nat.lt_succ_self j)
            rw [show expand p j = p ⟨j,Nat.lt_succ_self _⟩ by simp [expand]] at hPred
            simpa [hPred] using ht
          · simp [C,ht] at hp
      rw [he]
      refine @MeasurableSet.iUnion _ _ M _ _ fun p => ?_
      apply MeasurableSpace.measurableSet_generateFrom
      by_cases ht : p ⟨j,Nat.lt_succ_self _⟩∈A
      · exact Or.inr ⟨j+1,expand p,by simp [C,ht]⟩
      · exact Or.inl (by simp [C,ht])
    exact fun _ hA => hy hA
  · apply MeasurableSpace.generateFrom_le
    intro A hA
    rcases hA with rfl | ⟨n,w,rfl⟩
    · exact @MeasurableSet.empty FairTape MeasurableSpace.pi
    · exact measurable_fairPrefix n w

#print axioms fairPrefixFamily_generates

theorem preimage_fairPrefix_rec {Z : Type*} (read : Z→FairTape) (U : Set Z)
    (w : FairTape) (n : ℕ) :
    U∩(read ⁻¹' fairPrefix n w) =
      Nat.rec U (fun j P => P∩{x | read x j=w j}) n := by
  induction n with
  | zero => simp [fairPrefix]
  | succ n ih =>
    have he : fairPrefix (n+1) w = fairPrefix n w ∩ {s | s n=w n} := by
      ext s
      constructor
      · intro hs
        exact ⟨fun j hj => hs j (hj.trans_le (Nat.le_succ _)),hs n (Nat.lt_succ_self _)⟩
      · rintro ⟨hl,hn⟩ j hj
        by_cases h : j<n
        · exact hl j h
        · have heq : j=n := by omega
          subst j
          exact hn
    rw [he,preimage_inter,← inter_assoc,ih]
    rfl

/-- Factorization from the exact finite-prefix law alone. The probability
on the tape is constructed by physical pushforward and is uniquely
characterized by its fair finite-prefix probabilities. -/
theorem probability_product_from_fair_prefix_law (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (hμ : μ ≠ 0) (hsmall : small≤large)
    (read : X→FairTape) (hr : @Measurable X FairTape large _ read)
    (hlaw : ∀ (U : Set X), @MeasurableSet X small U →
      ∀ (w : FairTape) (n : ℕ),
        μ (Nat.rec U (fun j P => P∩{x | read x j=w j}) n) =
          (∏ j ∈ Finset.range n, ((2:ENNReal)⁻¹)^(j+1)) * μ U) :
    ∃ η : Measure FairTape, IsProbabilityMeasure η ∧
      (∀ n w, η (fairPrefix n w) = ∏ j ∈ Finset.range n, ((2:ENNReal)⁻¹)^(j+1)) ∧
      @Measure.map X (View X small × FairTape) large _ (fun x => (viewMap X small x,read x)) μ =
        (observable (large := large) μ hsmall univ).prod η := by
  let η : Measure FairTape := (μ univ)⁻¹ • @Measure.map X FairTape large _ read μ
  have hpos : μ univ ≠ 0 := fun e => hμ (Measure.measure_univ_eq_zero.mp e)
  have htop : μ univ ≠ ∞ := measure_ne_top μ univ
  have hηtotal : η univ=1 := by
    change ((μ univ)⁻¹ • @Measure.map X FairTape large _ read μ) univ = _
    rw [Measure.smul_apply,smul_eq_mul,
      @Measure.map_apply X FairTape large _ μ read hr _ MeasurableSet.univ,preimage_univ,
      ENNReal.inv_mul_cancel hpos htop]
  let hηp : IsProbabilityMeasure η := ⟨hηtotal⟩
  have hηread (n : ℕ) (w : FairTape) : η (fairPrefix n w) =
      ∏ j ∈ Finset.range n, ((2:ENNReal)⁻¹)^(j+1) := by
    change ((μ univ)⁻¹ • @Measure.map X FairTape large _ read μ) (fairPrefix n w) = _
    rw [Measure.smul_apply,smul_eq_mul,
      @Measure.map_apply X FairTape large _ μ read hr _ (measurable_fairPrefix n w),
      ← univ_inter (read ⁻¹' fairPrefix n w),preimage_fairPrefix_rec,
      hlaw univ (@MeasurableSet.univ X small),mul_comm _ (μ univ),ENNReal.inv_mul_cancel_left hpos htop]
  refine ⟨η,hηp,hηread,?_⟩
  let F : X→View X small × FairTape := fun x => (viewMap X small x,read x)
  have hf : @Measurable X (View X small × FairTape) large _ F :=
    (viewMap_measurable (large := large) hsmall).prodMk hr
  apply Measure.ext_prod
  intro V A hV hA
  let U := viewMap X small ⁻¹' V
  have hUsmall : @MeasurableSet X small U :=
    viewMap_measurable (large := small) (le_rfl : small≤small) hV
  let vR := @Measure.map X FairTape large _ read (@Measure.restrict X large μ U)
  have ht : vR univ = μ U := by
    change (@Measure.map X FairTape large _ read (@Measure.restrict X large μ U)) univ = _
    rw [@Measure.map_apply X FairTape large _ _ _ hr _ MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ]
  let hfinite : IsFiniteMeasure vR := ⟨ht.symm ▸ measure_lt_top μ U⟩
  have hmeasure : vR = μ U • η := by
    apply ext_of_generate_finite fairPrefixFamily fairPrefixFamily_generates fairPrefixFamily_pi
    · intro C hC
      rcases hC with rfl | ⟨n,w,rfl⟩
      · simp
      · change (@Measure.map X FairTape large _ read (@Measure.restrict X large μ U)) _ = _
        rw [@Measure.map_apply X FairTape large _ _ _ hr _ (measurable_fairPrefix n w),
          @Measure.restrict_apply X large μ U _ (hr (measurable_fairPrefix n w)),
          inter_comm,preimage_fairPrefix_rec,hlaw U hUsmall,
          Measure.smul_apply,smul_eq_mul,hηread,mul_comm]
    · rw [ht,Measure.smul_apply,smul_eq_mul,hηtotal,mul_one]
  change (@Measure.map X (View X small × FairTape) large _ F μ) (V ×ˢ A) = _
  rw [@Measure.map_apply X _ large _ μ F hf _ (hV.prod hA),Measure.prod_prod,
    observable_apply (large := large) μ hsmall _ hV,inter_univ]
  have he : F ⁻¹' (V ×ˢ A) = (read ⁻¹' A) ∩ U := by
    ext x
    exact and_comm
  rw [he,← @Measure.restrict_apply X large μ U _ (hr hA),
    ← @Measure.map_apply X FairTape large _ _ _ hr _ hA]
  change vR A = _
  rw [hmeasure,Measure.smul_apply,smul_eq_mul]

#print axioms probability_product_from_fair_prefix_law

theorem fairTape_probability_unique {η ξ : Measure FairTape}
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ]
    (hEq : ∀ n w, η (fairPrefix n w)=ξ (fairPrefix n w)) : η=ξ := by
  refine ext_of_generate_finite fairPrefixFamily fairPrefixFamily_generates fairPrefixFamily_pi
    ?_ (by simp)
  rintro A (rfl | ⟨n,w,rfl⟩)
  · simp
  · exact hEq n w

/-- The countably generated relatively atomless measured inclusion:
an actual observable-preserving map has the exact fair product law and
its measurable pullback is onto modulo null. -/
theorem countable_relative_product_representation (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (hμ : μ ≠ 0) (hsmall : small ≤ large)
    (hless : RelativeAtomless (large := large) μ small)
    (T : ℕ→Set X) (hT : ∀ n, @MeasurableSet X large (T n))
    (hgen : ∀ A : Set X, @MeasurableSet X large A →
      ∃ C : Set X, @MeasurableSet X (MeasurableSpace.generateFrom
        ({A : Set X | @MeasurableSet X small A} ∪ Set.range T)) C ∧
        (∀ᵐ x ∂μ, x∈C ↔ x∈A)) :
    ∃ (read : X→FairTape) (η : Measure FairTape),
      @Measurable X FairTape large _ read ∧ IsProbabilityMeasure η ∧
      (∀ n w, η (fairPrefix n w) = ∏ j ∈ Finset.range n, ((2:ENNReal)⁻¹)^(j+1)) ∧
      @Measure.map X (View X small × FairTape) large _ (fun x => (viewMap X small x,read x)) μ =
        (observable (large := large) μ hsmall univ).prod η ∧
      ∀ A : Set X, @MeasurableSet X large A →
        ∃ W : Set (View X small × FairTape), MeasurableSet W ∧
          ∀ᵐ x ∂μ, (viewMap X small x,read x)∈W ↔ x∈A := by
  obtain ⟨read,hr,hlaw,hgen'⟩ :=
    countable_relative_fair_representation (large := large) μ hsmall hless T hT hgen
  obtain ⟨η,hη,hηfair,hprod⟩ :=
    probability_product_from_fair_prefix_law (large := large) μ hμ hsmall read hr hlaw
  exact ⟨read,η,hr,hη,hηfair,hprod,hgen'⟩

#print axioms fairTape_probability_unique
#print axioms countable_relative_product_representation

end
end InvariantsAndUniversality.MeasureGeometry.RelativeDivisibility
