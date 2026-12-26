import IUWeak
import IUFinite
import IUReadout
import IUSymmetry

/-!
# Reading each source real, and then all of them at once

The observable is the given weak reduction on its original domain.
The sole off-domain convention is a constant zero real. The countable
enumeration used for Borel selection stays outside the extension.
-/

noncomputable section
namespace IU1082
open IUActualGroundForcing IU1071Corrected MeasureTheory Set Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open scoped Classical ENNReal

variable {M N : ZFSet.{0}}

theorem Weak.same {B : RandomModel N} {A : RandomModel M}
    {f : R N → R M} (hf : Weak B A f) {w v : Cantor}
    (hw : w ∈ R N) (hv : v ∈ R N) (he : B.ext w = B.ext v) :
    A.E (observation f w) (observation f v) := by
  rw [observation_apply f hw, observation_apply f hv]
  exact hf.hom ⟨w,hw⟩ ⟨v,hv⟩ ⟨hw,hv,he⟩

/-- The success event refers to membership in the actual target extension. -/
def success (A : RandomModel M) (f : R N → R M) (b : Cantor) : Set Cantor :=
  {w | w ∈ R N ∧ real b ∈ A.ext (observation f w)}

/-- The entire graph is Borel, before restricting the second variable
to the countable set of reals of the source. -/
theorem success_graph (B : RandomModel N) (A : RandomModel M)
    (f : R N → R M) (hf : Weak B A f) (ht : Truth A.P) :
    MeasurableSet {p : Cantor × Cantor | p.1 ∈ success A f p.2} := by
  obtain ⟨θ,hθ,read,_⟩ := A.bank ht
  have hm := R_measurable N B.count
  have ho := measurable_observation f hm hf.measurable
  have he : {p : Cantor × Cantor | p.1 ∈ success A f p.2} =
      Prod.fst ⁻¹' R N ∩ ⋃ i, {p | θ i (observation f p.1) = p.2} := by
    ext p
    simp only [success, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iUnion]
    apply and_congr_right
    intro hp
    have h : observation f p.1 ∈ R M := by
      rw [observation_apply f hp]
      exact (f ⟨p.1,hp⟩).property
    exact read _ _ h
  rw [he]
  exact (measurable_fst hm).inter (MeasurableSet.iUnion fun i =>
    measurableSet_eq_fun ((hθ i).comp (ho.comp measurable_fst)) measurable_snd)

theorem success_measurable (B : RandomModel N) (A : RandomModel M)
    (f : R N → R M) (hf : Weak B A f) (ht : Truth A.P) (b : Cantor) :
    MeasurableSet (success A f b) :=
  (measurable_id.prodMk (measurable_const (a := b))) (success_graph B A f hf ht)

/-- Send the common bound on the complement to zero. -/
theorem success_ae (μ : Measure Cantor) [IsProbabilityMeasure μ] {U : Set Cantor}
    (hU : MeasurableSet U) (h : ∀ δ : ℝ≥0∞, 0 < δ → δ < 1/32 → μ Uᶜ ≤ 4 * δ) :
    ∀ᵐ x ∂μ, x ∈ U := by
  apply (mem_ae_iff_prob_eq_one hU).mpr
  apply one_le_prob_iff.mp
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let δ := min ((ε : ℝ≥0∞) / 4) (1 / 64)
  have hd : 0 < δ := lt_min (ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by norm_num))
    (ENNReal.div_pos one_ne_zero (by norm_num))
  have hδ : δ < 1/32 := (min_le_right _ _).trans_lt (by norm_num)
  have hle : δ * 4 ≤ (ε : ℝ≥0∞) :=
    (ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))).mp (min_le_left _ _)
  rw [mul_comm] at hle
  rw [← tsub_le_iff_left, ← prob_compl_eq_one_sub hU]
  exact (h δ hd hδ).trans hle

/-- The mask is selected only after applying the corrected theorem to
the countable bank obtained from actual ground names. -/
theorem read_one (B : RandomModel N) (A : RandomModel M)
    (f : R N → R M) (hf : Weak B A f) (ht : Truth A.P) (hs : Symmetry N)
    (hfin : ∀ x ∈ R M, FiniteFragment (A.ext x))
    (b : Cantor) (hb : real b ∈ N) :
    ∀ᵐ w ∂fairHaar, w ∈ success A f b := by
  let e := physicalArithmeticAddress
  let s := physicalLetterDigits.symm
  let y (p : Cantor × Fin 1) := observation f p.1
  have hm := R_measurable N B.count
  have ha := R_ae N B.count
  have ho := measurable_observation f hm hf.measurable
  have hy : Measurable (fun p : {p : Cantor × Fin 1 // p.1 ∈ R N} => y p.val) :=
    ho.comp (measurable_fst.comp measurable_subtype_coe)
  obtain ⟨tag,_,_,decoder,_⟩ :=
    printed_finite_readout_10_7_1 (k := 1) Nat.one_pos e s (R N) hm
      (mem_ae_iff.mp ha) y hy (observation_fibres f hf.fibres)
  obtain ⟨θ,hθ,read,coded⟩ := A.bank ht
  have edges : ∀ᵐ w ∂fairHaar, ∀ (i : Fin 1) (t : Fin 64), ∃ (j : ℕ) (a : Fin 1),
      θ j (y (w,i)) = y (physicalFreeGroupChild e (s t) w,a) := by
    filter_upwards [ha] with w hw
    intro i t
    obtain ⟨hv,he⟩ := hs.child B (s t) hw
    obtain ⟨hw',hv',he'⟩ := hf.same hw hv he
    have mem := A.self_mem hv'
    rw [← he'] at mem
    obtain ⟨j,hj⟩ := (read _ _ hw').mp mem
    exact ⟨j,0,hj⟩
  apply success_ae fairHaar (success_measurable B A f hf ht b)
  intro δ hd hδ
  obtain ⟨n,T,_,works⟩ := decoder θ hθ edges δ hd hδ
  let c := physicalRosterInitialMask b
  obtain ⟨V,_,hV,recover⟩ := works c
  refine (measure_mono ?_).trans hV
  intro w hw
  by_contra hn
  obtain ⟨hwN,_,all⟩ := recover w hn
  apply hw
  refine ⟨hwN, ?_⟩
  let v := physicalRosterMask e c w
  obtain ⟨hvN,he⟩ := hs.mask B b hb hwN
  obtain ⟨hwM,hvM,heM⟩ := hf.same hwN hvN he
  let E := A.ext (observation f w)
  have L : FiniteFragment E := hfin _ hwM
  have hyw : real (y (w,0)) ∈ E := A.self_mem hwM
  have hyv : real (y (v,0)) ∈ E := by
    have mem := A.self_mem hvM
    rw [← heM] at mem
    exact mem
  have root {z : Cantor} (hz : real (y (z,0)) ∈ E) :
      real (tagged e y tag (z,0)) ∈ E :=
    (L.taggedRecord (z (e.symm (0,1))) (tag (z,0))).1 ⟨_,hz⟩
  have selected (p : Fin n → Bool) (t : Fin 64) :
      Square.Internal E (θ (T p t).1) := by
    obtain ⟨a,hg,eq⟩ := coded (T p t).1
    rw [eq]
    exact L.traces.evaluate a (A.ground_subset hwM hg)
  have answer : totalDecode θ T (tagged e y tag (w,0), tagged e y tag (v,0)) = b :=
    funext fun m => (all 0 0 m).trans (physicalRosterInitialMask_bits b m)
  have result := L.total T θ selected (root (z := w) hyw) (root (z := v) hyv)
  rw [answer] at result
  exact result

/-- External countability uses the injectivity of the concrete real coding. -/
theorem reals_countable (B : RandomModel N) : {b : Cantor | real b ∈ N}.Countable := by
  let : Countable (↥N) := B.count
  apply Set.countable_coe_iff.mp
  exact Function.Injective.countable
    (f := fun b : {b : Cantor // real b ∈ N} => (⟨real b.val,b.property⟩ : ↥N))
    (fun _ _ he => Subtype.ext (real_injective (congrArg Subtype.val he)))

/-- Fubini with the external counting measure is the simultaneous countable
intersection here. Even a single omitted real has positive counting mass. -/
theorem countable_intersection (B : RandomModel N) (A : RandomModel M)
    (f : R N → R M)
    (hm : MeasurableSet {p : Cantor × Cantor | p.1 ∈ success A f p.2})
    (h : ∀ b : Cantor, real b ∈ N → ∀ᵐ w ∂fairHaar, w ∈ success A f b) :
    SourceInclusion A f := by
  let X := {b : Cantor // real b ∈ N}
  let : Countable X := (reals_countable B).to_subtype
  have hX : MeasurableSet {p : Cantor × X | p.1 ∈ success A f p.2.val} :=
    (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)) hm
  have hall : ∀ᵐ w ∂fairHaar, ∀ᵐ b : X ∂Measure.count, w ∈ success A f b.val :=
    (Measure.ae_ae_comm (p := fun w (b : X) => w ∈ success A f b.val) hX).2
      (Measure.ae_count_iff.2 fun b => h _ b.property)
  filter_upwards [hall] with w hw
  intro hwN b hb
  have h' := (Measure.ae_count_iff.1 hw ⟨b,hb⟩).2
  rw [observation_apply f hwN] at h'
  exact h'

theorem read_source (B : RandomModel N) (A : RandomModel M)
    (f : R N → R M) (hf : Weak B A f) (ht : Truth A.P) (hs : Symmetry N)
    (hfin : ∀ x ∈ R M, FiniteFragment (A.ext x)) : SourceInclusion A f := by
  exact countable_intersection B A f (success_graph B A f hf ht)
    (read_one B A f hf ht hs hfin)

/-- One actual target extension simultaneously contains every source real. -/
theorem SourceInclusion.witness (B : RandomModel N) {A : RandomModel M}
    {f : R N → R M} (h : SourceInclusion A f) :
    ∃ x ∈ R M, ∀ b, real b ∈ N → real b ∈ A.ext x := by
  obtain ⟨w,hw,hh⟩ := ((R_ae N B.count).and h).exists
  exact ⟨_, (f ⟨w,hw⟩).property, hh hw⟩

/-- Omission by all actual random extensions rules out a weak reduction. -/
theorem omission (B : RandomModel N) (A : RandomModel M)
    (ht : Truth A.P) (hs : Symmetry N)
    (hfin : ∀ x ∈ R M, FiniteFragment (A.ext x))
    (b : Cantor) (hb : real b ∈ N) (hmiss : ∀ x ∈ R M, real b ∉ A.ext x) :
    ¬∃ f : R N → R M, Weak B A f := by
  rintro ⟨f,hf⟩
  obtain ⟨x,hx,hall⟩ := (read_source B A f hf ht hs hfin).witness B
  exact hmiss x hx (hall b hb)

end IU1082
