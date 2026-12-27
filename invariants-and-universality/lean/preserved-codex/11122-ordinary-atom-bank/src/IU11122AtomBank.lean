import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-!
The measure-theoretic part of geo:l:random (Geometry-of-Measure-Extensions,
6fcbf322f7427c66d562949b1380a8b2cf5c36c9, lines 1372–1386).
All measures of arbitrary sets are outer measures. The ambient mathematics is
ordinary measure theory. There is no axiom or interface for interpreting names.
-/

open MeasureTheory Set Function Filter
open scoped ENNReal Classical

namespace InvariantsUniversality.RandomAtomBank
noncomputable section

def UniversallyNull (Z : Set ℝ) : Prop :=
  ∀ μ : Measure ℝ, IsProbabilityMeasure μ → NullSingletonClass μ → μ Z = 0

theorem equivalent_probability (μ : Measure ℝ) [SFinite μ] (hne : μ ≠ 0) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ μ ≪ ν ∧ ν ≪ μ := by
  obtain ⟨ρ,hρ,h₁,h₂⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  have h : NeZero ρ := ⟨fun e => hne (Measure.measure_univ_eq_zero.mp (h₁ (by rw [e]; rfl)))⟩
  refine ⟨(ρ univ)⁻¹ • ρ,inferInstance,?_,?_⟩
  · intro s hs
    rw [Measure.smul_apply,smul_eq_mul] at hs
    exact h₁ ((mul_eq_zero.mp hs).resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top ρ _)))
  · intro s hs
    rw [Measure.smul_apply,smul_eq_mul,h₂ hs,mul_zero]

theorem UniversallyNull.null {Z : Set ℝ} (hZ : UniversallyNull Z)
    (μ : Measure ℝ) [SFinite μ] (hμ : NullSingletonClass μ) : μ Z = 0 := by
  by_cases e : μ = 0
  · rw [e]; rfl
  obtain ⟨ν,hν,h₁,h₂⟩ := equivalent_probability μ e
  exact h₁ (hZ ν hν ⟨fun x => h₂ (hμ.measure_singleton x)⟩)

def atoms (μ : Measure ℝ) : Set ℝ := {t | 0 < μ {t}}

theorem atoms_countable (μ : Measure ℝ) [SFinite μ] : (atoms μ).Countable :=
  Measure.countable_meas_level_set_pos (μ := μ) (measurable_id : Measurable (id : ℝ → ℝ))

theorem residual (μ : Measure ℝ) : NullSingletonClass (μ.restrict (atoms μ)ᶜ) := by
  constructor
  intro t
  rw [Measure.restrict_apply (measurableSet_singleton _)]
  by_cases h : t ∈ atoms μ
  · rw [singleton_inter_of_notMem (show t ∉ (atoms μ)ᶜ from fun e => e h),measure_empty]
  · exact measure_mono_null inter_subset_left (nonpos_iff_eq_zero.mp (not_lt.mp h))

theorem null_patch {Z : Set ℝ} (hZ : UniversallyNull Z)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ → ℝ} (hb : Measurable b) :
    ∃ N : Set ℝ, MeasurableSet N ∧ μ N = 0 ∧
      ∀ x, x ∉ N → b x ∈ Z → b x ∈ atoms (μ.map b) := by
  let ρ := μ.map b
  have h := hZ.null _ (residual ρ)
  rw [Measure.restrict_apply' (atoms_countable ρ).measurableSet.compl] at h
  obtain ⟨N,hN,hm,hn⟩ := exists_measurable_superset_of_null
    (Measure.preimage_null_of_map_null hb.aemeasurable h)
  exact ⟨N,hm,hn,fun x hx hz => by_contra fun he => hx (hN ⟨hz,he⟩)⟩

abbrev Payload := (ℕ → ℝ) × ℝ
abbrev Bits := ℕ → Bool

def GroundAgreement : Prop :=
  ∀ g : ℝ → ℝ, ∃ E : Set ℝ, 0 < volume E ∧ ∃ f : C(ℝ, ℝ), EqOn f g E

variable {J : Type*} (z : J ↪ ℝ) (indices : ℝ → ℕ → J) (code : ℝ → ℝ)

/-- Agreement is on possibly nonmeasurable E. The original data need not be measurable. -/
structure Agreement where
  E : Set ℝ
  pos : 0 < volume E
  b : ℝ → Payload
  borel : Measurable b
  agree : ∀ x ∈ E, b x = (fun n => z (indices x n), code x)

theorem agreement_of_ground (hg : GroundAgreement) :
    Nonempty (Agreement z indices code) := by
  let p (x : ℝ) : Payload := (fun n => z (indices x n),code x)
  obtain ⟨u,hu⟩ := exists_measurableEmbedding_real Payload
  obtain ⟨d,hd,he⟩ := hu.exists_measurable_extend (measurable_id : Measurable (id : Payload → Payload))
    (fun _ => inferInstance)
  obtain ⟨E,hE,f,hf⟩ := hg (u ∘ p)
  refine ⟨⟨E,hE,d ∘ f,hd.comp f.continuous.measurable,?_⟩⟩
  intro x hx
  exact (congrArg d (hf hx)).trans (congrFun he (p x))

variable {z indices code} (A : Agreement z indices code)

theorem Agreement.meas_symbol (n : ℕ) : Measurable (fun x => (A.b x).1 n) :=
  (measurable_pi_apply n).comp A.borel.fst

/-- The patches and bank are chosen before, and independently of, the bit array. -/
structure Bank where
  K : Set J
  countable : K.Countable
  N : ℕ → Set ℝ
  borel : ∀ n, MeasurableSet (N n)
  null : ∀ n, volume (N n) = 0
  valid : ∀ x ∈ A.E, ∀ n, x ∉ N n → indices x n ∈ K

theorem compress {Z : Set ℝ} (hZ : UniversallyNull Z) (hz : range z ⊆ Z) :
    Nonempty (Bank A) := by
  obtain ⟨μ,hμ,hv,_⟩ := equivalent_probability volume (NeZero.ne _)
  let law (n : ℕ) := μ.map (fun x => (A.b x).1 n)
  choose N hB hN hA using fun n => null_patch hZ μ (A.meas_symbol n)
  refine ⟨⟨z ⁻¹' (⋃ n, atoms (law n)),(countable_iUnion fun n =>
    atoms_countable (law n)).preimage z.injective,N,hB,fun n => hv (hN n),?_⟩⟩
  intro x hx n hn
  apply mem_iUnion.mpr
  refine ⟨n,?_⟩
  have e : (A.b x).1 n = z (indices x n) := congrArg (fun p : Payload => p.1 n) (A.agree x hx)
  rw [← e]
  exact hA n x hn (e.symm ▸ hz (mem_range_self _))

variable {A} (B : Bank A)

def Bank.core : Set ℝ := A.E \ ⋃ n, B.N n

theorem Bank.full : volume B.core = volume A.E :=
  measure_sdiff_null (measure_iUnion_null B.null)

theorem Bank.positive : 0 < volume B.core := B.full.symm ▸ A.pos

theorem Bank.admissible {x : ℝ} (hx : x ∈ B.core) (n : ℕ) : indices x n ∈ B.K :=
  B.valid x hx.1 n (fun h => hx.2 (mem_iUnion.mpr ⟨n,h⟩))

def Bank.tag (j : B.K) : ℝ := z j

def Bank.lookup (p : (B.K → Bits) × ℝ) : Bits :=
  Function.extend B.tag p.1 (fun _ _ => false) p.2

theorem Bank.lookup_on (r : B.K → Bits) (j : B.K) : B.lookup (r,B.tag j) = r j :=
  (show Injective B.tag from fun _ _ h => Subtype.ext (z.injective h)).extend_apply _ _ j

theorem Bank.lookup_off (p : (B.K → Bits) × ℝ) (h : p.2 ∉ range B.tag) :
    B.lookup p = fun _ => false :=
  Function.extend_apply' _ _ _ h

/-- Joint measurability, with an all-false default outside the bank of symbols. -/
theorem Bank.lookup_borel : Measurable B.lookup := by
  let _ : Countable B.K := B.countable.to_subtype
  intro s hs
  have e : B.lookup ⁻¹' s =
      (⋃ j : B.K, {p : (B.K → Bits) × ℝ | p.2 = B.tag j} ∩
        {p | p.1 j ∈ s}) ∪
      ({p | p.2 ∉ range B.tag} ∩ { _p | (fun _ => false) ∈ s}) := by
    ext p
    constructor
    · intro hp
      by_cases h : p.2 ∈ range B.tag
      · obtain ⟨j,hj⟩ := h
        left
        refine mem_iUnion.mpr ⟨j,hj.symm,?_⟩
        have hh : B.lookup p = p.1 j := by
          simpa only [hj] using B.lookup_on p.1 j
        exact (congrArg (· ∈ s) hh).mp hp
      · exact Or.inr ⟨h,(congrArg (· ∈ s) (B.lookup_off p h)).mp hp⟩
    · rintro (h | ⟨h,h'⟩)
      · obtain ⟨j,hj,h'⟩ := mem_iUnion.mp h
        have hh : B.lookup p = p.1 j := by
          simpa only [← (show p.2 = B.tag j from hj)] using B.lookup_on p.1 j
        exact (congrArg (· ∈ s) hh).mpr h'
      · exact (congrArg (· ∈ s) (B.lookup_off p h)).mpr h'
  rw [e]
  exact (MeasurableSet.iUnion fun j =>
    (measurableSet_eq_fun measurable_snd measurable_const).inter
      (((measurable_pi_apply j).comp measurable_fst) hs)).union
    ((measurable_snd (countable_range B.tag).measurableSet.compl).inter
      (measurable_const hs))

structure Evaluator where
  eval : ℝ × (ℕ → Bits) → ℝ
  borel : Measurable eval

variable (V : Evaluator)

/-- The actual countable readout on a bit array, without any name semantics. -/
def readout (indices : ℝ → ℕ → J) (code : ℝ → ℝ) (r : J → Bits) (x : ℝ) : ℝ :=
  V.eval (code x,fun n => r (indices x n))

def Bank.run (p : (B.K → Bits) × ℝ) : ℝ :=
  V.eval ((A.b p.2).2,fun n => B.lookup (p.1,(A.b p.2).1 n))

theorem Bank.run_borel : Measurable (B.run V) :=
  V.borel.comp ((A.borel.snd.comp measurable_snd).prodMk (measurable_pi_iff.mpr fun n =>
    B.lookup_borel.comp (measurable_fst.prodMk ((A.meas_symbol n).comp measurable_snd))))

def Bank.project (r : J → Bits) (j : B.K) : Bits := r j

theorem Bank.project_borel : Measurable B.project :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply j.val

theorem Bank.compatible (r : J → Bits) (x : ℝ) (hx : x ∈ B.core) :
    B.run V (B.project r,x) = readout V indices code r x := by
  unfold Bank.run readout
  rw [A.agree x hx.1]
  apply congrArg V.eval
  refine Prod.ext rfl (funext fun n => ?_)
  exact B.lookup_on (B.project r) ⟨indices x n,B.admissible hx n⟩

/-- Lusin and extension in one construction. A compact part of the measurable
graph projects by a closed embedding. Tietze extends its second coordinate.
A probability equivalent to volume avoids any boundedness assumption on E or f. -/
theorem continuous_on_positive {E : Set ℝ} (hE : 0 < volume E)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∃ K : Set ℝ, IsCompact K ∧ 0 < volume (E ∩ K) ∧ ContinuousOn f K ∧
      ∃ g : C(ℝ, ℝ), EqOn g f K := by
  obtain ⟨μ,hμ,hv,hm⟩ := equivalent_probability volume (NeZero.ne _)
  have he : μ E ≠ 0 := fun h => hE.ne' (hv h)
  let T (x : ℝ) := (x,f x)
  have ht : Measurable T := measurable_id.prodMk hf
  let G := {p : ℝ × ℝ | f p.1 = p.2}
  have hG : MeasurableSet G := measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd
  obtain ⟨C,hCG,hC,hsmall⟩ := hG.exists_isCompact_sdiff_lt (measure_ne_top (μ.map T) G) he
  rw [Measure.map_apply ht (hG.diff hC.measurableSet)] at hsmall
  let K := Prod.fst '' C
  have hK : IsCompact K := hC.image continuous_fst
  have hp : 0 < volume (E ∩ K) := by
    apply pos_iff_ne_zero.mpr
    intro h
    have hle : E \ (E ∩ K) ⊆ T ⁻¹' (G \ C) := by
      intro x hx
      exact ⟨rfl,fun h' => hx.2 ⟨hx.1,T x,h',rfl⟩⟩
    have hlt := (measure_mono (μ := μ) hle).trans_lt hsmall
    rw [measure_sdiff_null (hm h)] at hlt
    exact lt_irrefl _ hlt
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let π : C → ℝ := fun p => p.val.1
  have hc : Continuous π := continuous_fst.comp continuous_subtype_val
  have eq (p : C) : f (π p) = p.val.2 := hCG p.property
  have hi : Injective π := by
    intro p q e
    exact Subtype.ext (Prod.ext e ((eq p).symm.trans ((congrArg f e).trans (eq q))))
  obtain ⟨g,hg⟩ := ContinuousMap.exists_extension' (hc.isClosedEmbedding hi)
    (⟨fun p : C => p.val.2,continuous_snd.comp continuous_subtype_val⟩ : C(C, ℝ))
  have hs : EqOn g f K := by
    rintro _ ⟨p,hp,rfl⟩
    exact (congrFun hg ⟨p,hp⟩).trans (eq ⟨p,hp⟩).symm
  exact ⟨K,hK,hp,g.continuous.continuousOn.congr hs.symm,g,hs⟩

theorem Bank.continuous_readout (r : J → Bits) :
    ∃ K : Set ℝ, IsCompact K ∧ 0 < volume (B.core ∩ K) ∧
      ∃ g : C(ℝ, ℝ), EqOn g (readout V indices code r) (B.core ∩ K) := by
  obtain ⟨K,hK,hp,_,g,hg⟩ := continuous_on_positive B.positive
    ((B.run_borel V).comp (measurable_const.prodMk measurable_id :
      Measurable (fun x : ℝ => (B.project r,x))))
  exact ⟨K,hK,hp,g,fun x hx => (hg hx.2).trans (B.compatible V r x hx.1)⟩

section Sections
variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]

/-- An arbitrary outer-positive set need not itself be a Fubini domain.
Take the measurable set of points whose sections are conull first.
No uniform exceptional set in the parameter is assumed. -/
theorem sections_full {E : Set ℝ} {S : Set (ℝ × Ω)} (hS : MeasurableSet S)
    (h : ∀ x ∈ E, ∀ᵐ w ∂ν, (x,w) ∈ S) :
    ∀ᵐ w ∂ν, volume (E \ {x | (x,w) ∈ S}) = 0 := by
  let H := {x : ℝ | ν (Prod.mk x ⁻¹' Sᶜ) = 0}
  have hm : MeasurableSet H :=
    measurableSet_eq_fun (measurable_measure_prodMk_left hS.compl) measurable_const
  have he : E ⊆ H := fun x hx => ae_iff.mp (h x hx)
  have hp : ∀ᵐ x ∂(volume.restrict H), ∀ᵐ w ∂ν, (x,w) ∈ S :=
    (ae_restrict_mem hm).mono fun _ hx => ae_iff.mpr hx
  filter_upwards [(Measure.ae_ae_comm (p := fun x w => (x,w) ∈ S) hS).mp hp] with w hw
  have hn := ae_iff.mp hw
  rw [Measure.restrict_apply' hm] at hn
  refine measure_mono_null ?_ hn
  exact fun _ hx => ⟨hx.2,he hx.1⟩

theorem section_lower_bound {E : Set ℝ} {S : Set (ℝ × Ω)} (hS : MeasurableSet S)
    (h : ∀ x ∈ E, ∀ᵐ w ∂ν, (x,w) ∈ S) :
    ∀ᵐ w ∂ν, volume E ≤ volume {x | (x,w) ∈ S} := by
  filter_upwards [sections_full ν hS h] with w hw
  conv_lhs => rw [← measure_sdiff_null hw]
  exact measure_mono (by intro x hx; exact by_contra fun e => hx.2 ⟨hx.1,e⟩)

/-- A product-measurable family of null sections cannot cover every old point
almost surely on a positive condition. This is a statement about measurable
sets, independent of how such a set might be obtained. -/
theorem no_null_cover {E : Set ℝ} (hE : 0 < volume E)
    {P : Set Ω} (hP : 0 < ν P) {S : Set (ℝ × Ω)} (hS : MeasurableSet S)
    (hn : ∀ᵐ w ∂(ν.restrict P), volume {x | (x,w) ∈ S} = 0) :
    ¬ ∀ x ∈ E, ∀ᵐ w ∂(ν.restrict P), (x,w) ∈ S := by
  intro h
  have hz : ∀ᵐ _w ∂(ν.restrict P), False :=
    ((section_lower_bound (ν.restrict P) hS h).and hn).mono
      fun _ hw => hE.not_ge (hw.1.trans_eq hw.2)
  have he : (ν.restrict P) univ = 0 := by simpa using ae_iff.mp hz
  exact hP.ne' ((Measure.restrict_apply_univ P).symm.trans he)

end Sections

/-- A single bank handles every input array and every supplied jointly Borel
evaluator. The last clause is the ordinary measurable-section obstruction. -/
def Bank.Conclusion (Z : Set ℝ) : Prop :=
  B.K.Countable ∧ (z '' B.K).Countable ∧ z '' B.K ⊆ Z ∧
  MeasurableSet (⋃ n, B.N n) ∧ volume (⋃ n, B.N n) = 0 ∧
  B.core ⊆ A.E ∧ volume B.core = volume A.E ∧ 0 < volume B.core ∧
  (∀ x ∈ B.core, ∀ n, indices x n ∈ B.K) ∧
  Measurable B.lookup ∧
  (∀ V : Evaluator, Measurable (B.run V) ∧
    Measurable (fun p : (J → Bits) × ℝ => B.run V (B.project p.1,p.2)) ∧
    ∀ r : J → Bits,
      EqOn (fun x => B.run V (B.project r,x)) (readout V indices code r) B.core ∧
      ∃ K : Set ℝ, IsCompact K ∧ 0 < volume (B.core ∩ K) ∧
        ∃ g : C(ℝ, ℝ), EqOn g (readout V indices code r) (B.core ∩ K)) ∧
  ∀ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν],
    ∀ P : Set Ω, 0 < ν P → ∀ S : Set (ℝ × Ω), MeasurableSet S →
    (∀ᵐ w ∂(ν.restrict P), volume {x | (x,w) ∈ S} = 0) →
    ¬ ∀ x ∈ B.core, ∀ᵐ w ∂(ν.restrict P), (x,w) ∈ S

theorem late_of_agreement {Z : Set ℝ} (hZ : UniversallyNull Z) (hz : range z ⊆ Z)
    (A : Agreement z indices code) : ∃ B : Bank A, B.Conclusion Z := by
  obtain ⟨B⟩ := compress A hZ hz
  refine ⟨B,B.countable,B.countable.image _,(image_subset_range _ _).trans hz,
    MeasurableSet.iUnion B.borel,measure_iUnion_null B.null,sdiff_subset,
    B.full,B.positive,fun _ hx => B.admissible hx,B.lookup_borel,?_,?_⟩
  · intro V
    exact ⟨B.run_borel V,(B.run_borel V).comp
      ((B.project_borel.comp measurable_fst).prodMk measurable_snd),
      fun r => ⟨fun x hx => B.compatible V r x hx,B.continuous_readout V r⟩⟩
  · intro Ω _ ν _ P hP S hS hn
    exact no_null_cover ν B.positive hP hS hn

/-- From the printed ground hypothesis and arbitrary (not necessarily Borel)
symbol and code data. No passage from this theorem to a forcing extension
is asserted. -/
theorem late_of_ground {Z : Set ℝ} (hZ : UniversallyNull Z) (hz : range z ⊆ Z)
    (hg : GroundAgreement) (indices : ℝ → ℕ → J) (code : ℝ → ℝ) :
    ∃ A : Agreement z indices code, ∃ B : Bank A, B.Conclusion Z := by
  obtain ⟨A⟩ := agreement_of_ground z indices code hg
  exact ⟨A,late_of_agreement hZ hz A⟩

end
end InvariantsUniversality.RandomAtomBank
