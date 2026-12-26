import IU1084Scoped

/-! # Coded laws and disintegration for §10.8.4

Theorems `IU1084.Laws.lawInputs` and `IU1084.Laws.distributionInputs` discharge the
analytical input to the retained argument. The ground tables, symmetry and
extension preservation used here are explicit parameters. This file does
not assert the unconditional reverse-inclusion theorem.

Import exactly the checked IU1084Scoped entry. Its original source is unchanged.
-/

/- OrderedLaw.lean -/
/-! A quantile sampler from the masses of countably many nested tests.
No diffuseness assumption is imposed on the observed law. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open Set MeasurableSpace

structure Cuts where
  B : ℕ → Code
  D : ℕ → Code
  chain : ∀ i j, (B i).denote ⊆ (B j).denote ∨ (B j).denote ⊆ (B i).denote
  decode : ∀ x, evaluate D (evaluate B x) = x

namespace Cuts

variable (C : Cuts)

def sample (μ : Measure Cantor) (t : ℝ) : Cantor :=
  fun i => decide (t ≤ μ.real (C.B i).denote)

@[simp] theorem sample_bit (μ : Measure Cantor) (t : ℝ) (i : ℕ) :
    C.sample μ t i = true ↔ t ≤ μ.real (C.B i).denote := by simp [sample]

theorem sample_measurable (μ : Measure Cantor) : Measurable (C.sample μ) := by
  apply Measurable.of_eval
  intro i
  have h : Measurable (fun t : ℝ => if t ≤ μ.real (C.B i).denote then true else false) :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  simpa [sample] using h

def cylinder (s : Finset ℕ) : Set Cantor := {x | ∀ i ∈ s, x i = true}

theorem cylinder_measurable (s : Finset ℕ) : MeasurableSet (cylinder s) := by
  simp only [cylinder,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (Code.bit i).measurable

theorem generate_cylinders : (inferInstance : MeasurableSpace Cantor) =
    generateFrom (Set.range cylinder) := by
  apply le_antisymm _ (generateFrom_le (by rintro _ ⟨s,rfl⟩; exact cylinder_measurable s))
  intro U hU
  obtain ⟨a,rfl⟩ := Code.exists_of_measurable hU
  clear hU
  induction a with
  | bit i =>
    apply measurableSet_generateFrom
    exact ⟨{i},by ext; simp [cylinder,Code.denote]⟩
  | neg a ih => exact ih.compl
  | join f ih => exact MeasurableSet.iUnion ih

theorem cylinder_pi : IsPiSystem (Set.range cylinder) := by
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
  exact ⟨s ∪ t,by ext; simp [cylinder,or_imp,forall_and]⟩

theorem least (s : Finset ℕ) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, (C.B i).denote ⊆ (C.B j).denote := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s _ ih =>
    by_cases h : s.Nonempty
    · obtain ⟨i,hi,H⟩ := ih h
      rcases C.chain a i with h|h
      · refine ⟨a,by simp,fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact Subset.rfl
        · exact h.trans (H j hj)
      · refine ⟨i,Finset.mem_insert_of_mem hi,fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact h
        · exact H j hj
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem sampler (μ : Measure Cantor) [IsProbabilityMeasure μ] :
    uniformReal.map (C.sample μ) = μ.map (evaluate C.B) := by
  apply ext_of_generate_finite _ generate_cylinders cylinder_pi
  · rintro _ ⟨s,rfl⟩
    rw [Measure.map_apply (C.sample_measurable μ) (cylinder_measurable s),
      Measure.map_apply (evaluate_measurable C.B) (cylinder_measurable s)]
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,H⟩ := C.least s hs
      have he : C.sample μ ⁻¹' cylinder s = Iic (μ.real (C.B i).denote) := by
        ext t
        simp only [mem_preimage,cylinder,mem_ofPred_eq,sample_bit,mem_Iic]
        exact ⟨fun h => h i hi,fun h j hj => h.trans (measureReal_mono (H j hj))⟩
      have hf : evaluate C.B ⁻¹' cylinder s = (C.B i).denote := by
        ext x
        simp only [mem_preimage,cylinder,mem_ofPred_eq,evaluate,decide_eq_true_eq]
        exact ⟨fun h => h i hi,fun h j hj => H j hj h⟩
      rw [he,hf,uniformReal_Iic _ measureReal_nonneg measureReal_le_one,ofReal_measureReal]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs,show cylinder ∅ = univ by ext; simp [cylinder]]
  · rw [Measure.map_apply (C.sample_measurable μ) .univ,
      Measure.map_apply (evaluate_measurable C.B) .univ]
    simp

def quant (μ : Measure Cantor) (t : ℝ) : Cantor := evaluate C.D (C.sample μ t)

theorem quant_measurable (μ : Measure Cantor) : Measurable (C.quant μ) :=
  (evaluate_measurable _).comp (C.sample_measurable μ)

theorem quant_law (μ : Measure Cantor) [IsProbabilityMeasure μ] :
    uniformReal.map (C.quant μ) = μ := by
  change uniformReal.map (evaluate C.D ∘ C.sample μ) = _
  rw [← Measure.map_map (evaluate_measurable _) (C.sample_measurable _),C.sampler,
    Measure.map_map (evaluate_measurable _) (evaluate_measurable _),
    show evaluate C.D ∘ evaluate C.B = id from funext C.decode,Measure.map_id]

theorem recovered (μ : Measure Cantor) [IsProbabilityMeasure μ] :
    ∀ᵐ t ∂uniformReal, evaluate C.B (C.quant μ t) = C.sample μ t := by
  have h : ∀ᵐ y ∂uniformReal.map (C.sample μ), evaluate C.B (evaluate C.D y) = y := by
    rw [C.sampler]
    apply (ae_map_iff (evaluate_measurable C.B).aemeasurable
      (measurableSet_eq_fun ((evaluate_measurable C.B).comp (evaluate_measurable C.D))
        measurable_id)).mpr
    exact .of_forall fun x => by simp [C.decode]
  exact ae_of_ae_map (C.sample_measurable μ).aemeasurable h

end Cuts
end IU1084.Laws
end

/- MixedLaw.lean -/
/-! Quantile inversion off atoms and identification of atoms by positive-width intervals.
The same tests work for an unconditional or a conditional probability. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open Set

structure Grid where
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  bounds : ∀ n, 0 < lo n ∧ lo n < hi n ∧ hi n < 1
  dense : ∀ a b : ℝ, 0 < a → a < b → b < 1 → ∃ n, a < lo n ∧ hi n < b

namespace Cuts
variable (C : Cuts)

theorem sample_between (μ : Measure Cantor) {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (he : C.sample μ a = C.sample μ b) : C.sample μ t = C.sample μ a := by
  funext i
  apply Bool.eq_iff_iff.mpr
  constructor
  · simp only [sample_bit]
    exact hat.trans
  · rw [he,sample_bit,sample_bit]
    exact htb.trans

theorem wide [IsProbabilityMeasure μ] {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (he : C.sample μ a = C.sample μ b) :
    μ {C.quant μ a} ≠ 0 := by
  intro h
  have hz : uniformReal (Ioo a b) = 0 := by
    have hh : uniformReal (C.quant μ ⁻¹' {C.quant μ a}) = 0 := by
      rw [← Measure.map_apply (C.quant_measurable μ) (measurableSet_singleton _),
        C.quant_law,h]
    apply measure_mono_null _ hh
    intro t ht
    exact congrArg (evaluate C.D) (C.sample_between μ ht.1.le ht.2.le he)
  rw [uniformReal,Measure.restrict_apply measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Ioo ha hb),Real.volume_Ioo] at hz
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hz

def paired (μ : Measure Cantor) (L : Grid) (x : Cantor) (n : ℕ) : Prop :=
  C.sample μ (L.lo n) = evaluate C.B x ∧ C.sample μ (L.hi n) = evaluate C.B x

theorem atom_iff (μ : Measure Cantor) [IsProbabilityMeasure μ] (L : Grid) (x : Cantor) :
    μ {x} ≠ 0 ↔ ∃ n, C.paired μ L x n := by
  constructor
  · intro hx
    let A := C.sample μ ⁻¹' {evaluate C.B x} ∩ Ioo 0 1
    have hm : uniformReal A ≠ 0 := by
      have he : evaluate C.B ⁻¹' {evaluate C.B x} = {x} := by
        ext z
        exact (Function.LeftInverse.injective (show Function.LeftInverse
          (evaluate C.D) (evaluate C.B) from C.decode)).eq_iff
      have H : A =ᵐ[uniformReal] C.sample μ ⁻¹' {evaluate C.B x} := by
        filter_upwards [ae_uniformReal_between] with t ht
        exact propext (and_iff_left ht)
      rw [measure_congr H,← Measure.map_apply (C.sample_measurable μ)
        (measurableSet_singleton _),C.sampler,Measure.map_apply (evaluate_measurable _)
          (measurableSet_singleton _),he]
      exact hx
    let : NullSingletonClass uniformReal := by unfold uniformReal; infer_instance
    have hh : ¬ A.Subsingleton := fun h => hm (h.measure_zero uniformReal)
    obtain ⟨a,ha,b,hb,hne⟩ := not_subsingleton_iff.mp hh
    wlog hab : a < b generalizing a b
    · exact this b hb a ha hne.symm (lt_of_le_of_ne (le_of_not_gt hab) hne.symm)
    have ea : C.sample μ a = evaluate C.B x := ha.1
    have eb : C.sample μ b = evaluate C.B x := hb.1
    obtain ⟨n,hn,hn'⟩ := L.dense a b ha.2.1 hab hb.2.2
    have h := (L.bounds n).2.1
    exact ⟨n,(C.sample_between μ hn.le (h.trans hn').le (ea.trans eb.symm)).trans ea,
      (C.sample_between μ (hn.trans h).le hn'.le (ea.trans eb.symm)).trans ea⟩
  · rintro ⟨n,h₁,h₂⟩
    obtain ⟨a,b,c⟩ := L.bounds n
    have h := C.wide a.le b c.le (h₁.trans h₂.symm)
    rwa [quant,h₁,C.decode] at h

/-- Compare the lower cumulative mass at x with the target cut heights. -/
def changeLaw (μ ν : Measure Cantor) (x : Cantor) : Cantor :=
  evaluate C.D (fun i => decide (∀ j, ν.real (C.B i).denote < μ.real (C.B j).denote →
    x ∈ (C.B j).denote))

theorem changeLaw_quant [IsProbabilityMeasure μ] (ν : Measure Cantor)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (he : evaluate C.B (C.quant μ t) = C.sample μ t)
    (hd : μ {C.quant μ t} = 0) :
    C.changeLaw μ ν (C.quant μ t) = C.quant ν t := by
  unfold changeLaw quant
  apply congrArg (evaluate C.D)
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,sample_bit]
  have test (j) : C.quant μ t ∈ (C.B j).denote ↔ t ≤ μ.real (C.B j).denote := by
    rw [← C.sample_bit μ,← he]
    simp [evaluate]
  constructor
  · intro H
    by_contra! ht'
    obtain ⟨v,hv',hvt⟩ := exists_between ht'
    have hv : 0 ≤ v := measureReal_nonneg.trans hv'.le
    have eq : C.sample μ v = C.sample μ t := by
      funext j
      rw [Bool.eq_iff_iff,sample_bit,sample_bit]
      exact ⟨fun h => (test j).mp (H j (hv'.trans_le h)),hvt.le.trans⟩
    have hw := C.wide hv hvt ht.2.le eq
    rw [quant,eq] at hw
    exact hw hd
  · exact fun h j hj => (test j).mpr (h.trans hj.le)

theorem changeLaw_ac [IsProbabilityMeasure μ] (A : Set Cantor)
    (ha : ∀ x ∈ A, μ {x} = 0) (hm : MeasurableSet A)
    {f : Cantor → Cantor} (hf : Measurable f) (he : ∀ x, f x = C.changeLaw μ fairHaar x) :
    (μ.restrict A).map f ≪ fairHaar := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [Measure.map_apply hf hs,Measure.restrict_apply (hf hs),← C.quant_law μ,
    Measure.map_apply (C.quant_measurable μ) ((hf hs).inter hm)]
  have hz' : uniformReal (C.quant fairHaar ⁻¹' s) = 0 := by
    rwa [← Measure.map_apply (C.quant_measurable _) hs,C.quant_law]
  refine measure_mono_null_ae ?_ hz'
  filter_upwards [C.recovered μ,ae_uniformReal_between] with t ht hu
  rintro ⟨hs',ha'⟩
  have H : f (C.quant μ t) ∈ s := hs'
  rwa [he,C.changeLaw_quant fairHaar hu ht (ha _ ha')] at H

theorem changeLaw_inverse [IsProbabilityMeasure μ] (A : Set Cantor)
    (ha : ∀ x ∈ A, μ {x} = 0)
    {f g : Cantor → Cantor} (hf : ∀ x, f x = C.changeLaw μ fairHaar x)
    (hg : ∀ x, g x = C.changeLaw fairHaar μ x)
    {E : Set Cantor} (hm : MeasurableSet E)
    (he : ∀ x, x ∈ E → x ∈ A ∧ g (f x) ≠ x) : μ E = 0 := by
  rw [← C.quant_law μ,Measure.map_apply (C.quant_measurable μ) hm]
  let : NullSingletonClass fairHaar :=
    InvariantsUniversality.Chapter8.ClassHitTests.fairHaar_atomless
  apply measure_mono_null_ae _ (measure_empty (μ := uniformReal))
  filter_upwards [C.recovered μ,C.recovered fairHaar,ae_uniformReal_between] with t ht ht' hu
  intro h
  obtain ⟨a,b⟩ := he _ h
  apply b
  rw [hf,C.changeLaw_quant fairHaar hu ht (ha _ a),hg,
    C.changeLaw_quant μ hu ht' (measure_singleton _)]

end Cuts
end IU1084.Laws
end

/- GroundComparisons.lean -/
/-! Elementary replacement on raw Borel graphs in the actual transitive model.
Only numerical relations on ω × ω are used as parameters of the selector. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open IU16410

def Matrix (V : ZFSet.{0}) (P : ℕ → ℕ → Prop) :=
  ∃ T ∈ V, ∀ i j, pair (nat i) (nat j) ∈ T ↔ P i j

namespace Syntax
variable (h : Ground V) {f g : ℕ → Code}

include h in
theorem entry (hf : Coded V f) (n) : (f n).raw ∈ V :=
  h.right (h.transitive.mem_trans ((mem_graph (fun i => (f i).raw) n _).mpr rfl) hf)

include h in
theorem negs (hf : Coded V f) : Coded V (fun n => (f n).neg) :=
  h.tag (h.num 0) hf

include h in
theorem joins (hf : Coded V f) : (Code.join f).raw ∈ V :=
  h.chk.toGroundBase.pair (h.num 1) hf

include h in
theorem constant {a : Code} (ha : a.raw ∈ V) : Coded V (fun _ => a) := by
  simpa [Coded] using h.step ha ha

variable (S : RandomModel V)

include h in
theorem meets (hf : Coded V f) (hg : Coded V g) :
    Coded V (fun i => (f i).meet (g i)) := by
  let F := graph fun i => (f i).raw
  let G := graph fun i => (g i).raw
  let s (i j : ℕ) := if j = 0 then pair (nat 0) (f i).raw else pair (nat 0) (g i).raw
  have hf' := entry h hf
  have hg' := entry h hg
  have hs (i) : graph (s i) ∈ V := h.step (h.chk.toGroundBase.pair (h.num 0) (hf' i))
    (h.chk.toGroundBase.pair (h.num 0) (hg' i))
  have H : graph (fun i => graph (s i)) ∈ V := by
    apply h.formGraph _ (P := fun i e => ∃ a ∈ V, ∃ b ∈ V, ∃ r ∈ V,
      pair i a ∈ F ∧ pair i b ∈ G ∧ e = pair i r ∧
        Canonical.stepSpec V ZFSet.omega (nat 0) (pair (nat 0) a) (pair (nat 0) b) r)
    · apply h.replacement (Q := fun t => ∃ a ∈ V, ∃ b ∈ V, ∃ r ∈ V,
        pair (t 1).val a ∈ (t 2).val ∧ pair (t 1).val b ∈ (t 3).val ∧
        (t 0).val = pair (t 1).val r ∧ Canonical.stepSpec V (t 4).val (t 5).val
          (pair (t 5).val a) (pair (t 5).val b) r)
        (push ⟨F,hf⟩ (push ⟨G,hg⟩ (push ⟨_,h.infinity⟩ (fun _ => ⟨_,h.num 0⟩))))
      · unfold Canonical.stepSpec
        first_order h
      · exact fun _ _ => Iff.rfl
    · exact hs
    · intro n e _
      have H' (r) (hr : r ∈ V) := Canonical.step_iff h
        (h.chk.toGroundBase.pair (h.num 0) (hf' n))
        (h.chk.toGroundBase.pair (h.num 0) (hg' n)) hr
      constructor
      · rintro ⟨a,_,b,_,r,hr,ha,hb,rfl,H'⟩
        obtain rfl := (mem_graph _ _ _).mp ha
        obtain rfl := (mem_graph _ _ _).mp hb
        exact congrArg _ ((Canonical.step_iff h
          (h.chk.toGroundBase.pair (h.num 0) (hf' n))
          (h.chk.toGroundBase.pair (h.num 0) (hg' n)) hr).mp H')
      · rintro rfl
        exact ⟨_,hf' n,_,hg' n,_,hs n,(mem_graph _ _ _).mpr rfl,
          (mem_graph _ _ _).mpr rfl,rfl,(H' _ (hs n)).mpr rfl⟩
  have hraw (i : ℕ) : ((f i).meet (g i)).raw =
      pair (nat 0) (pair (nat 1) (graph (s i))) := by
    simp only [Code.meet,Code.raw,apply_ite Code.raw,s]
  unfold Coded
  simp only [hraw]
  exact h.tag (h.num 0) (h.tag (h.num 1) H)

def choose (P : ℕ → ℕ → Prop) (f g : ℕ → Code) (i : ℕ) : Code :=
  Code.join fun j => if P i j then f j else g j

def row (V T F G O i r : ZFSet.{0}) :=
  ∀ z ∈ V, z ∈ r ↔ ∃ j ∈ O, ∃ u ∈ V, z = pair j u ∧
    ((pair i j ∈ T ∧ pair j u ∈ F) ∨ (pair i j ∉ T ∧ pair j u ∈ G))

set_option maxHeartbeats 1000000 in
include h in
theorem choices {P : ℕ → ℕ → Prop} (ht : Matrix V P)
    (hf : Coded V f) (hg : Coded V g) : Coded V (choose P f g) := by
  obtain ⟨T,hT,HT⟩ := ht
  let F := graph fun i => (f i).raw
  let G := graph fun i => (g i).raw
  let s (i j : ℕ) := (if P i j then f j else g j).raw
  let test (i j u : ZFSet.{0}) :=
    (pair i j ∈ T ∧ pair j u ∈ F) ∨ (pair i j ∉ T ∧ pair j u ∈ G)
  have he (i j u) : test (nat i) (nat j) u ↔ u = s i j := by
    by_cases hp : P i j <;> simp [test,HT,F,G,mem_graph,hp,s,eq_comm]
  have hm (i j) : s i j ∈ V := by
    unfold s
    split
    · exact entry h hf _
    · exact entry h hg _
  have hs (i) : graph (s i) ∈ V := by
    apply h.formGraph _ (P := fun j e => ∃ u ∈ V, e = pair j u ∧ test (nat i) j u)
    · apply h.replacement (Q := fun t => ∃ u ∈ V, (t 0).val = pair (t 1).val u ∧
        ((pair (t 2).val (t 1).val ∈ (t 3).val ∧ pair (t 1).val u ∈ (t 4).val) ∨
        (pair (t 2).val (t 1).val ∉ (t 3).val ∧ pair (t 1).val u ∈ (t 5).val)))
        (push ⟨_,h.num i⟩ (push ⟨_,hT⟩ (push ⟨F,hf⟩ (fun _ => ⟨G,hg⟩))))
      · first_order h
      · exact fun _ _ => Iff.rfl
    · exact hm i
    · intro j e _
      simp [he,hm]
  have hr (i) {r} (hr : r ∈ V) :
      row V T F G ZFSet.omega (nat i) r ↔ r = graph (s i) := by
    have hz (z) : (∃ j ∈ ZFSet.omega, ∃ u ∈ V, z = pair j u ∧ test (nat i) j u) ↔
        z ∈ graph (s i) := by
      constructor
      · rintro ⟨j,hj,u,_,rfl,H⟩
        obtain ⟨n,rfl⟩ := (omega_iff _).mp hj
        exact (mem_graph _ _ _).mpr ((he _ _ _).mp H).symm
      · intro hh
        obtain ⟨j,rfl⟩ := mem_range.mp hh
        exact ⟨_,nat_omega j,_,hm i j,rfl,(he _ _ _).mpr rfl⟩
    constructor
    · intro H
      exact ZFSet.ext fun z => ⟨fun a => (hz z).mp ((H z (h.transitive.mem_trans a hr)).mp a),
        fun a => (H z (h.transitive.mem_trans a (hs i))).mpr ((hz z).mpr a)⟩
    · rintro rfl z _
      exact (hz z).symm
  apply h.tag (h.num 1) (s := fun i => graph (s i))
  apply h.formGraph _ (P := fun i e => ∃ r ∈ V, e = pair i r ∧ row V T F G ZFSet.omega i r)
  · apply h.replacement (Q := fun t => ∃ r ∈ V, (t 0).val = pair (t 1).val r ∧
      row V (t 2).val (t 3).val (t 4).val (t 5).val (t 1).val r)
      (push ⟨_,hT⟩ (push ⟨F,hf⟩ (push ⟨G,hg⟩ (fun _ => ⟨_,h.infinity⟩))))
    · unfold row
      first_order h
    · exact fun _ _ => Iff.rfl
  · exact hs
  · intro i e _
    constructor
    · rintro ⟨r,hr',rfl,H⟩
      exact congrArg (pair _) ((hr i hr').mp H)
    · rintro rfl
      exact ⟨_,hs i,rfl,(hr i (hs i)).mpr rfl⟩

include h S in
theorem compose (p : PullbackClosure V) (hf : Coded V f) (hg : Coded V g) :
    Coded V (fun i => (g i).pullBit f) :=
  h.right (show pair (nat 1) (graph fun i => ((g i).pullBit f).raw) ∈ V from
    p.code_pull S hf (joins h hg))

theorem compose_eval (f g : ℕ → Code) (x : Cantor) :
    evaluate (fun i => (g i).pullBit f) x = evaluate g (evaluate f x) := by
  funext i
  have hh := Code.denote_pullBit (s := f) (f := evaluate f) (by simp [evaluate]) (g i)
  simp [evaluate,hh]

end Syntax
end IU1084.Laws
end

/- CalibratedLaw.lean -/
/-! Coded calibration from a chain of separating tests and four numerical
comparison matrices. The exception set is an actual raw code for disagreement. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open Syntax IU16410

namespace Cuts
variable (C : Cuts)

structure Internal (V : ZFSet.{0}) : Prop where
  tests : Coded V C.B
  decoder : Coded V C.D

structure Heights (V : ZFSet.{0}) (μ : Measure Cantor) (L : Grid) : Prop where
  low : Matrix V (fun n i => L.lo n ≤ μ.real (C.B i).denote)
  high : Matrix V (fun n i => L.hi n ≤ μ.real (C.B i).denote)
  forward : Matrix V (fun i j => fairHaar.real (C.B i).denote < μ.real (C.B j).denote)
  backward : Matrix V (fun i j => μ.real (C.B i).denote < fairHaar.real (C.B j).denote)

variable (h : Ground V) (S : RandomModel V) (p : PullbackClosure V)
  {C : Cuts} {L : Grid}

include h in
theorem profile {u : ℕ → ℝ}
    (H : Matrix V (fun n i => u n ≤ μ.real (C.B i).denote)) (n) :
    real (C.sample μ (u n)) ∈ V := by
  obtain ⟨T,hT,hT'⟩ := H
  apply h.buildReal _ (Q := fun s => pair (s 1).val (s 0).val ∈ (s 2).val)
    (push ⟨_,h.num n⟩ (fun _ => ⟨_,hT⟩))
  · first_order h
  · intro i
    rw [sample_bit]
    exact hT' n i

include h in
theorem atom_mem [IsProbabilityMeasure μ] (I : C.Internal V) (H : C.Heights V μ L)
    {x : Cantor} (hx : μ {x} ≠ 0) : real x ∈ V := by
  obtain ⟨n,hx',_⟩ := (C.atom_iff μ L x).mp hx
  have hh := h.evaluate _ I.decoder (profile h (C := C) (μ := μ) (u := L.lo) H.low n)
  rwa [hx',C.decode] at hh

include h in
theorem match_code (I : C.Internal V) (u : ℕ → ℝ)
    (H : Matrix V (fun n i => u n ≤ μ.real (C.B i).denote)) :
    ∃ f, Coded V f ∧ ∀ x n, x ∈ (f n).denote ↔ C.sample μ (u n) = evaluate C.B x := by
  let a := Syntax.choose (fun n i => u n ≤ μ.real (C.B i).denote)
    (fun i => (C.B i).neg) C.B
  refine ⟨fun i => (a i).neg,negs h (choices h H (negs h I.tests) I.tests),?_⟩
  intro x n
  simp only [a,Syntax.choose,Code.denote,Set.mem_compl_iff,Set.mem_iUnion,not_exists,
    funext_iff]
  apply forall_congr'
  intro i
  rw [Bool.eq_iff_iff,sample_bit]
  simp only [evaluate,decide_eq_true_eq]
  by_cases ha : u n ≤ μ.real (C.B i).denote <;> simp [ha,Code.denote]

include h S in
theorem diffuse_code [IsProbabilityMeasure μ] (I : C.Internal V) (H : C.Heights V μ L) :
    ∃ a : Code, a.raw ∈ V ∧ a.denote = {x | μ {x} = 0} := by
  obtain ⟨f,hf,Hf⟩ := match_code h (μ := μ) I L.lo H.low
  obtain ⟨g,hg,Hg⟩ := match_code h (μ := μ) I L.hi H.high
  refine ⟨_,S.neg_mem (joins h (meets h hf hg)),?_⟩
  ext x
  simp only [Code.denote,Set.mem_compl_iff,Set.mem_iUnion,Code.denote_meet,
    Set.mem_inter_iff,Hf,Hg,Set.mem_ofPred_eq]
  exact (not_congr (C.atom_iff μ L x).symm).trans not_not

include h S p in
theorem coded_change (I : C.Internal V)
    (H : Matrix V (fun i j => ν.real (C.B i).denote < μ.real (C.B j).denote)) :
    ∃ f, Coded V f ∧ ∀ x, evaluate f x = C.changeLaw μ ν x := by
  have h0 : Code.empty.raw ∈ V := S.meet_mem (a := Code.bit 0) (h.num 0)
    (S.neg_mem (c := Code.bit 0) (h.num 0))
  have hh := negs h (choices h H (negs h I.tests) (constant h h0))
  refine ⟨_,compose h S p hh I.decoder,fun x => ?_⟩
  rw [compose_eval]
  apply congrArg (evaluate C.D)
  funext i
  rw [Bool.eq_iff_iff]
  simp only [evaluate,decide_eq_true_eq, Syntax.choose,Code.denote,Set.mem_compl_iff,
    Set.mem_iUnion,not_exists]
  apply forall_congr'
  intro j
  by_cases hlt : ν.real (C.B i).denote < μ.real (C.B j).denote <;>
    simp [hlt,Code.denote,Code.denote_empty]

include h S in
theorem mismatch {f g : ℕ → Code} (hf : Coded V f) (hg : Coded V g) :
    ∃ e : Code, e.raw ∈ V ∧ ∀ x, x ∈ e.denote ↔ evaluate f x ≠ evaluate g x := by
  let a := Code.join (fun n => (f n).meet (g n).neg)
  let b := Code.join (fun n => (g n).meet (f n).neg)
  have ha : a.raw ∈ V := joins h (meets h hf (negs h hg))
  have hb : b.raw ∈ V := joins h (meets h hg (negs h hf))
  refine ⟨_,S.neg_mem (S.meet_mem (S.neg_mem ha) (S.neg_mem hb)),?_⟩
  intro x
  rw [Code.denote,Set.mem_compl_iff,Code.denote_meet]
  apply not_congr
  have H' (i : ℕ) : evaluate f x i = evaluate g x i ↔
      (x ∈ (f i).denote ↔ x ∈ (g i).denote) := by
    rw [Bool.eq_iff_iff]; simp only [evaluate,decide_eq_true_eq]
  simp only [a,b,Code.denote,Code.denote_meet,Set.mem_inter_iff,Set.mem_compl_iff,
    Set.mem_iUnion,not_exists,not_and,not_not,funext_iff,H']
  exact ⟨fun ⟨H,K⟩ i => ⟨H i,K i⟩,fun H => ⟨fun i => (H i).mp,fun i => (H i).mpr⟩⟩

include h S p in
theorem calibration [IsProbabilityMeasure μ] (I : C.Internal V) (H : C.Heights V μ L) :
    Calibration V μ := by
  refine ⟨fun _ hx => atom_mem h I H hx,?_⟩
  obtain ⟨a,ha,ha'⟩ := diffuse_code h S I H
  obtain ⟨f,hf,Hf⟩ := coded_change h S p (μ := μ) (ν := fairHaar) I H.forward
  obtain ⟨g,hg,Hg⟩ := coded_change h S p (μ := fairHaar) (ν := μ) I H.backward
  have hi : Coded V Code.bit := h.identity
  obtain ⟨e,he,He⟩ := mismatch h S (compose h S p hf hg) hi
  have hh (x : Cantor) : x ∈ e.denote ↔ evaluate g (evaluate f x) ≠ x := by
    have id' : evaluate Code.bit x = x := by
      funext i
      rw [Bool.eq_iff_iff]
      exact decide_eq_true_iff
    rw [He,compose_eval,id']
  have hd : ∀ x ∈ a.denote, μ {x} = 0 := by rw [ha']; exact fun _ hx => hx
  refine ⟨a,ha,ha',f,g,hf,hg,C.changeLaw_ac _ hd a.measurable (evaluate_measurable _) Hf,
    a.meet e,S.meet_mem ha he,?_,?_⟩
  · apply C.changeLaw_inverse _ hd Hf Hg (a.meet e).measurable
    intro x hx
    rw [Code.denote_meet] at hx
    exact ⟨hx.1,(hh x).mp hx.2⟩
  · intro x hx hn
    exact by_contra fun h' => hn (by rw [Code.denote_meet]; exact ⟨hx,(hh x).mpr h'⟩)

end Cuts
end IU1084.Laws
end

/- CompareMass.lean -/
/-! Binary comparison using only the empty-prefix entry of the supplied label
relation. There is no construction of the label relation in this file. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open InvariantsUniversality.Chapter4.Eggleston hiding Cantor
open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace Compare

def head (b : Bool) : Set Cantor := {x | x 0 = b}

theorem head_cell (b : Bool) : head b = cantorPrefixObservations.cell 1 (fun _ => b) := by
  rw [cantorPrefixObservations_cell]
  ext x
  simp [PiNat.mem_cylinder_iff,head]

theorem head_mass (b : Bool) : fairHaar.real (head b) = 1 / 2 := by
  have he (b' : Bool) : fairHaar.real (head b') = fairHaar.real (head b) := by
    unfold Measure.real
    rw [head_cell,head_cell,cantorPrefixObservations_cell,cantorPrefixObservations_cell,
      haar_cylinder_eq 1 (fun _ => b') (fun _ => b)]
  have hh : (head true)ᶜ = head false := by ext; simp [head]
  have hm : MeasurableSet (head true) := (Code.bit 0).measurable
  have hv : fairHaar.real Set.univ = 1 := by simp [Measure.real]
  have e := he false
  rw [← hh,measureReal_compl hm,he true,hv] at e
  linarith

theorem half (b : Bool) {U : Set Cantor} (hu : MeasurableSet U) :
    fairHaar.real (dropCantorPrefix 1 ⁻¹' U ∩ head b) = fairHaar.real U / 2 := by
  have e := congrArg (fun m : Measure Cantor => m U)
    (map_drop_haarCylinderProbability 1 (fun _ => b))
  change (Measure.map _ _) U = fairHaar U at e
  rw [Measure.map_apply (dropCantorPrefix_measurable 1) hu,haarCylinderProbability,
    ← head_cell,Measure.smul_apply,Measure.restrict_apply (hu.preimage (dropCantorPrefix_measurable 1)),
    smul_eq_mul] at e
  have H := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv] at H
  change (fairHaar.real (head b))⁻¹ * fairHaar.real _ = fairHaar.real U at H
  rw [head_mass] at H
  norm_num at H
  linarith

def tailBits (n : ℕ) : Code := .bit (n+1)

theorem tail_correct (a : Code) :
    (a.pullBit tailBits).denote = dropCantorPrefix 1 ⁻¹' a.denote :=
  Code.denote_pullBit (fun _ _ => Iff.rfl) a

def mix (a b : Code) : Code :=
  (((a.pullBit tailBits).meet (.bit 0)).neg.meet
    (((b.pullBit tailBits).neg.meet (.neg (.bit 0))).neg)).neg

theorem mix_mass (a b : Code) :
    fairHaar.real (mix a b).denote =
      fairHaar.real a.denote / 2 + (1 - fairHaar.real b.denote) / 2 := by
  have hh : (Code.bit 0).neg.denote = head false := by ext; simp [Code.denote,head]
  have he : (mix a b).denote = (dropCantorPrefix 1 ⁻¹' a.denote ∩ head true) ∪
      (dropCantorPrefix 1 ⁻¹' b.denoteᶜ ∩ head false) := by
    unfold mix
    rw [Code.denote,Code.denote_meet,Code.denote,Code.denote,Code.denote_meet,Code.denote_meet,
      Code.denote,hh,Code.denote,tail_correct,tail_correct,Set.compl_inter,compl_compl,compl_compl]
    rfl
  have hd : Disjoint (dropCantorPrefix 1 ⁻¹' a.denote ∩ head true)
      (dropCantorPrefix 1 ⁻¹' b.denoteᶜ ∩ head false) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Bool.noConfusion ((show x 0 = true from hx.2).symm.trans hy.2)
  have ho : MeasurableSet (head false) := hh ▸ (Code.bit 0).neg.measurable
  rw [he,measureReal_union hd (((dropCantorPrefix_measurable 1) b.measurable.compl).inter ho),
    half _ a.measurable,half _ b.measurable.compl,measureReal_compl b.measurable]
  simp [Measure.real]

def emptyNo := Dyadic.number (n := 0) (fun _ => false)

theorem half_test (U : Set Cantor) : Dyadic.majority U emptyNo ↔ 1 / 2 < fairHaar.real U := by
  have h (s : Fin 0 → Bool) : cantorPrefixObservations.cell 0 (Dyadic.pad s) = Set.univ := by
    rw [cantorPrefixObservations_cell]
    ext x
    simp
  have he : fairHaar.real Set.univ = 1 := by simp [Measure.real]
  constructor
  · rintro ⟨n,s,hs,hp⟩
    unfold emptyNo Dyadic.number at hs
    have hn : n = 0 := (Nat.pair_eq_pair.mp hs).1
    subst n
    rwa [h,Set.univ_inter,he] at hp
  · intro hp
    refine ⟨0,fun _ => false,rfl,?_⟩
    rwa [h,Set.univ_inter,he]

theorem test {L : ZFSet.{0}} (hl : RandomRaw.Labels V L) {a : Code} (ha : a.raw ∈ V) :
    a.raw ∈ RandomRaw.carrier V ∧ pair (pair a.raw (nat 0)) (nat (Nat.pair 0 emptyNo)) ∈ L ↔
      1 / 2 < fairHaar.real a.denote := by
  have H (hp : a.raw ∈ RandomRaw.carrier V) :
      pair (pair a.raw (nat 0)) (nat (Nat.pair 0 emptyNo)) ∈ L ↔
        1 / 2 < fairHaar.real a.denote := by
    let p : ↥(RandomRaw.carrier V) := ⟨_,hp⟩
    have h : RandomRaw.code p = a := Code.raw_injective (RandomRaw.raw p)
    exact (hl p 0 _).trans (by simp [nat_injective.eq_iff,Nat.pair_eq_pair,h,half_test])
  constructor
  · exact fun ⟨hp,h'⟩ => (H hp).mp h'
  · intro hm
    have hn : fairHaar a.denote ≠ 0 := by
      intro hz
      norm_num [Measure.real,hz] at hm
    have hp : a.raw ∈ RandomRaw.carrier V := mem_sep.mpr ⟨ha,_,rfl,hn⟩
    exact ⟨hp,(H hp).mpr hm⟩

variable {f g : ℕ → Code}

theorem mix_coded (h : Ground V) (S : RandomModel V) (p : Symmetry V)
    (hf : Coded V f) (hg : Coded V g) : Coded V (fun i => mix (f i) (g i)) := by
  have ht : Coded V tailBits := p.recursive _ ActualTotalRecursiveIn.succ
  have hz : Coded V (fun _ => Code.bit 0) := Syntax.constant h (a := Code.bit 0) (h.num 0)
  exact Syntax.negs h (Syntax.meets h
    (Syntax.negs h (Syntax.meets h (Syntax.compose h S p.toPullbackClosure ht hf) hz))
    (Syntax.negs h (Syntax.meets h (Syntax.negs h (Syntax.compose h S p.toPullbackClosure ht hg))
      (Syntax.negs h hz))))

end Compare
end IU1084.Laws
end

/- MassMatrices.lean -/
/-! Construction in V of the full strict order of two sequences of probabilities. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open IU16410
open InvariantsUniversality.InvariantChoice.FiniteSlices

theorem matrix (h : Ground V) {P : ℕ → ℕ → Prop} {Q : Env V → Prop} (s : Env V)
    (hq : IU1084.D Q) (he : ∀ i j, Q (push ⟨pair (nat i) (nat j),
      h.chk.toGroundBase.pair (h.num i) (h.num j)⟩ s) ↔ P i j) :
    Matrix V P := by
  obtain ⟨T,hT,H⟩ := h.separate (h.chk.toGroundBase.prod h.infinity h.infinity)
    (P := fun x => ∃ p : x ∈ V, Q (push ⟨x,p⟩ s)) s hq
    (fun x => ⟨fun hx => ⟨x.property,hx⟩,fun ⟨_,hx⟩ => hx⟩)
  refine ⟨T,hT,fun i j => ?_⟩
  rw [H _ (h.chk.toGroundBase.pair (h.num i) (h.num j)),← he]
  exact ⟨fun ⟨_,_,hh⟩ => hh,fun hh =>
    ⟨pair_mem_prod.mpr ⟨nat_omega _,nat_omega _⟩,_,hh⟩⟩

def leftIndex (n : ℕ) := n.unpair.1
def rightIndex (n : ℕ) := n.unpair.2

theorem unpair_iff (i j : ℕ) (u : ZFSet.{0}) :
    u ∈ ZFSet.omega ∧ pair u (nat i) ∈ Canonical.left ∧ pair u (nat j) ∈ Canonical.right ↔
    u = nat (Nat.pair i j) := by
  constructor
  · rintro ⟨hu,h₁,h₂⟩
    obtain ⟨n,rfl⟩ := (omega_iff _).mp hu
    simp only [Canonical.left,Canonical.right,mem_graph,nat_injective.eq_iff] at h₁ h₂
    rw [← h₁,← h₂,Nat.pair_unpair]
  · rintro rfl
    simp [Canonical.left,Canonical.right,mem_graph,nat_omega]

namespace Compare
variable {f g : ℕ → Code}

theorem label_relation (h : Ground V) (m : MeasureTables) (p : Symmetry V)
    {u : ℕ → Code} (hc : Coded V u) :
    Matrix V (fun i j => 1/2 < fairHaar.real (u (Nat.pair i j)).denote) := by
  have hl : Canonical.left ∈ V := p.recursive _ ActualTotalRecursiveIn.left
  have hr : Canonical.right ∈ V := p.recursive _ ActualTotalRecursiveIn.right
  obtain ⟨L,hL,H⟩ := m.labels h
  let F := graph fun n => (u n).raw
  let z := nat (Nat.pair 0 emptyNo)
  let P (O A B F C L Z W e : ZFSet.{0}) :=
    ∃ n ∈ O, ∃ a ∈ O, ∃ b ∈ O, e = pair a b ∧ pair n a ∈ A ∧ pair n b ∈ B ∧
      ∃ w ∈ C, pair n w ∈ F ∧ pair (pair w Z) W ∈ L
  apply matrix h (Q := fun s => P (s 1).val (s 2).val (s 3).val (s 4).val (s 5).val
    (s 6).val (s 7).val (s 8).val (s 0).val)
    (push ⟨_,h.infinity⟩ (push ⟨_,hl⟩ (push ⟨_,hr⟩ (push ⟨F,hc⟩
     (push ⟨_,m.positive h⟩ (push ⟨_,hL⟩ (push ⟨_,h.num 0⟩ (fun _ => ⟨z,h.num _⟩))))))))
  · unfold P
    first_order h
  · intro i j
    let n := Nat.pair i j
    change P ZFSet.omega Canonical.left Canonical.right F (RandomRaw.carrier V) L (nat 0) z
      (pair (nat i) (nat j)) ↔ _
    have HH := test H (a := u n) (Syntax.entry h hc n)
    constructor
    · rintro ⟨k,hk,a,_,b,_,he,ha,hb,w,hw,hf',hl'⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp he
      obtain rfl := (unpair_iff i j k).mp ⟨hk,ha,hb⟩
      obtain rfl := (mem_graph _ _ _).mp hf'
      exact HH.mp ⟨hw,hl'⟩
    · intro hlt
      obtain ⟨hn,ha,hb⟩ := (unpair_iff i j (nat n)).mpr rfl
      obtain ⟨hw,hw'⟩ := HH.mpr hlt
      exact ⟨_,hn,_,nat_omega i,_,nat_omega j,rfl,ha,hb,_,hw,(mem_graph _ _ _).mpr rfl,hw'⟩

theorem reindex (h : Ground V) (S : RandomModel V) (p : Symmetry V)
    (hf : Coded V f) {r : ℕ → ℕ} (hr : graph (fun i => nat (r i)) ∈ V) :
    Coded V (fun i => f (r i)) := by
  have hh := Syntax.compose h S p.toPullbackClosure (f := f)
    (g := fun i => Code.bit (r i)) hf hr
  simpa only [Code.pullBit] using hh

theorem swap_half (a b : ℝ) : 1/2 < b/2 + (1-a)/2 ↔ a < b := by
  constructor <;> intro h <;> linarith

theorem less (h : Ground V) (m : MeasureTables) (S : RandomModel V) (p : Symmetry V)
    (hf : Coded V f) (hg : Coded V g) :
    Matrix V (fun i j => fairHaar.real (f i).denote < fairHaar.real (g j).denote) := by
  have hl : Canonical.left ∈ V := p.recursive _ ActualTotalRecursiveIn.left
  have hr : Canonical.right ∈ V := p.recursive _ ActualTotalRecursiveIn.right
  let u (n : ℕ) := mix (g n.unpair.2) (f n.unpair.1)
  have hc : Coded V u := mix_coded h S p
    (reindex h S p hg (r := fun n => n.unpair.2) hr)
    (reindex h S p hf (r := fun n => n.unpair.1) hl)
  obtain ⟨T,hT,H⟩ := label_relation h m p hc
  refine ⟨T,hT,fun i j => ?_⟩
  rw [H]
  simp only [u,Nat.unpair_pair,mix_mass,swap_half]

theorem law_mass (c : ℕ → Code) (a : Code) :
    (law c).real a.denote = fairHaar.real (a.pullBit c).denote := by
  have hh := Code.denote_pullBit (s := c) (f := evaluate c) (by simp [evaluate]) a
  rw [hh,Measure.real,law,Measure.map_apply (evaluate_measurable _) a.measurable]
  rfl

end Compare
end IU1084.Laws
end

/- FairGrid.lean -/
/-! Enumerate dense pairs of fair heights with ground index graphs. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open IU16410
open InvariantsUniversality.InvariantChoice.FiniteSlices

theorem reverseNeg (h : Ground V) {P : ℕ → ℕ → Prop} (hp : Matrix V P) :
    Matrix V (fun i j => ¬ P j i) := by
  obtain ⟨T,ht,H⟩ := hp
  apply matrix h (Q := fun s => ∃ i ∈ V, ∃ j ∈ V,
    (s 0).val = pair i j ∧ pair j i ∉ (s 1).val) (fun _ => ⟨_,ht⟩)
  · first_order h
  · intro i j
    change (∃ a ∈ V, ∃ b ∈ V, pair (nat i) (nat j) = pair a b ∧ pair b a ∉ T) ↔ _
    simp [pair_inj,h.num,H]

def alt (P : ℕ → ℕ → Prop) (r : ℕ → ℕ) (a n : ℕ) : ℕ :=
  if P n.unpair.1 n.unpair.2 then r n else a

theorem alt_graph (h : Ground V) (p : Symmetry V) {P : ℕ → ℕ → Prop}
    (hp : Matrix V P) (r : ℕ → ℕ) (hr : graph (fun n => nat (r n)) ∈ V) (a : ℕ) :
    graph (fun i => nat (alt P r a i)) ∈ V := by
  obtain ⟨T,ht,H⟩ := hp
  have hl : Canonical.left ∈ V := p.recursive _ ActualTotalRecursiveIn.left
  have hr' : Canonical.right ∈ V := p.recursive _ ActualTotalRecursiveIn.right
  let F := graph (fun n => nat (r n))
  let Q (A B R T a i e : ZFSet.{0}) := ∃ l ∈ V, ∃ k ∈ V, ∃ t ∈ V,
    pair i l ∈ A ∧ pair i k ∈ B ∧ pair i t ∈ R ∧
    ((pair l k ∈ T ∧ e = pair i t) ∨ (pair l k ∉ T ∧ e = pair i a))
  apply h.formGraph _ (P := Q Canonical.left Canonical.right F T (nat a))
  · apply h.replacement (Q := fun s => Q (s 2).val (s 3).val (s 4).val (s 5).val
      (s 6).val (s 1).val (s 0).val) (push ⟨_,hl⟩ (push ⟨_,hr'⟩
        (push ⟨F,hr⟩ (push ⟨_,ht⟩ (fun _ => ⟨_,h.num a⟩)))))
    · unfold Q
      first_order h
    · exact fun _ _ => Iff.rfl
  · exact fun _ => h.num _
  · intro n e _
    simp only [Q,Canonical.left,Canonical.right,F,mem_graph]
    by_cases ht' : P n.unpair.1 n.unpair.2 <;>
      simp [alt,h.num,H,ht']

namespace Cuts
variable (C : Cuts)

def value (i : ℕ) := fairHaar.real (C.B i).denote

theorem dense (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ i, a < C.value i ∧ C.value i < b := by
  obtain ⟨t,hat,htb⟩ := exists_between hab
  by_contra! H
  have he : C.sample fairHaar t = C.sample fairHaar b := by
    funext i
    rw [Bool.eq_iff_iff,sample_bit,sample_bit]
    exact ⟨fun h => H i (hat.trans_le h),htb.le.trans⟩
  let : NullSingletonClass fairHaar :=
    InvariantsUniversality.Chapter8.ClassHitTests.fairHaar_atomless
  exact C.wide (ha.trans hat).le htb hb.le he (measure_singleton _)

theorem grid (h : Ground V) (p : Symmetry V)
    (hi : ∀ i, 0 < C.value i ∧ C.value i < 1)
    (hc : Matrix V (fun i j => C.value i < C.value j)) :
    ∃ (L : Grid) (l r : ℕ → ℕ), (∀ n, L.lo n = C.value (l n)) ∧
      (∀ n, L.hi n = C.value (r n)) ∧
      graph (fun n => nat (l n)) ∈ V ∧ graph (fun n => nat (r n)) ∈ V := by
  obtain ⟨i,_,hil⟩ := C.dense (1/4) (1/2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨j,hjl,_⟩ := C.dense (1/2) (3/4) (by norm_num) (by norm_num) (by norm_num)
  let P := fun a b => C.value a < C.value b
  let l := alt P (fun n => n.unpair.1) i
  let r := alt P (fun n => n.unpair.2) j
  have bounds (n) : 0 < C.value (l n) ∧ C.value (l n) < C.value (r n) ∧ C.value (r n) < 1 := by
    refine ⟨(hi _).1,?_,(hi _).2⟩
    by_cases hh : P n.unpair.1 n.unpair.2
    · simpa only [l,r,alt,ite_eq_left hh] using (show C.value n.unpair.1 < C.value n.unpair.2 from hh)
    · simpa only [l,r,alt,ite_eq_right hh] using hil.trans hjl
  have dense' (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
      ∃ n, a < C.value (l n) ∧ C.value (r n) < b := by
    obtain ⟨u,hau,hub⟩ := C.dense a b ha hab hb
    obtain ⟨v,huv,hvb⟩ := C.dense (C.value u) b (hi u).1 hub hb
    refine ⟨Nat.pair u v,?_⟩
    simp [l,r,alt,P,huv,hau,hvb]
  exact ⟨⟨fun n => C.value (l n),fun n => C.value (r n),bounds,dense'⟩,l,r,fun _ => rfl,
    fun _ => rfl,alt_graph h p hc _ (p.recursive _ ActualTotalRecursiveIn.left) i,
    alt_graph h p hc _ (p.recursive _ ActualTotalRecursiveIn.right) j⟩

theorem heights (h : Ground V) (m : MeasureTables) (p : Symmetry V) (S : RandomModel V)
    (I : C.Internal V) (hi : ∀ i, 0 < C.value i ∧ C.value i < 1)
    (f : ℕ → Code) (hf : Coded V f)
    (he : ∀ i, μ.real (C.B i).denote = fairHaar.real (f i).denote) :
    ∃ L, C.Heights V μ L := by
  obtain ⟨L,l,r,Hl,Hr,hl,hr⟩ := C.grid h p hi (Compare.less h m S p I.tests I.tests)
  have upper (u : ℕ → ℝ) (a : ℕ → ℕ) (H : ∀ n, u n = C.value (a n))
      (ha : graph (fun i => nat (a i)) ∈ V) :
      Matrix V (fun n i => u n ≤ μ.real (C.B i).denote) := by
    have hh := reverseNeg h (Compare.less h m S p hf
      (Compare.reindex h S p I.tests (r := a) ha))
    simpa only [not_lt,H,value,he] using hh
  refine ⟨L,upper _ l Hl hl,upper _ r Hr hr,?_,?_⟩
  · simpa only [he] using Compare.less h m S p I.tests hf
  · simpa only [he] using Compare.less h m S p hf I.tests

theorem push (h : Ground V) (m : MeasureTables) (p : Symmetry V) (S : RandomModel V)
    (I : C.Internal V) (hi : ∀ i, 0 < C.value i ∧ C.value i < 1)
    {c} (hc : Coded V c) : Calibration V (law c) := by
  have : IsProbabilityMeasure (law c) := ⟨by
    rw [law,Measure.map_apply (evaluate_measurable c) .univ,Set.preimage_univ,measure_univ]⟩
  obtain ⟨_,H⟩ := C.heights h m p S I hi _
    (Syntax.compose h S p.toPullbackClosure hc I.tests) (fun i => Compare.law_mass c (C.B i))
  exact calibration h S p.toPullbackClosure I H

end Cuts
end IU1084.Laws
end

/- CutSyntax.lean -/
/-! A small calculus of indexed predicates represented by one ground code graph.
Countable existential quantification is a restricted join over the actual pairing. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open IU16410
open InvariantsUniversality.InvariantChoice.FiniteSlices

abbrev Rec (f : ℕ → ℕ) := ActualTotalRecursiveIn ∅ f
abbrev L (n : ℕ) := n.unpair.1
abbrev Rn (n : ℕ) := n.unpair.2
abbrev entryBit (t i : ℕ) := Rn (L^[i] t)
def digit (t i : ℕ) := entryBit t i ≠ 0

def Represents (V : ZFSet.{0}) (P : ℕ → Cantor → Prop) :=
  ∃ f, Coded V f ∧ ∀ n x, x ∈ (f n).denote ↔ P n x

namespace Represents
variable {P Q : ℕ → Cantor → Prop} {f g : ℕ → ℕ}
variable (h : Ground V) (S : RandomModel V) (p : Symmetry V)

theorem congr (hp : Represents V P) (he : ∀ n x, P n x ↔ Q n x) : Represents V Q := by
  obtain ⟨a,hc,H⟩ := hp
  exact ⟨a,hc,fun n x => (H _ _).trans (he n x)⟩

include h in
theorem neg (hp : Represents V P) : Represents V (fun n x => ¬ P n x) := by
  obtain ⟨a,hc,H⟩ := hp
  exact ⟨_,Syntax.negs h hc,fun n x => not_congr (H n x)⟩

include h in
theorem and (hp : Represents V P) (hq : Represents V Q) :
    Represents V (fun n x => P n x ∧ Q n x) := by
  obtain ⟨a,hc,H⟩ := hp
  obtain ⟨b,hd,G⟩ := hq
  refine ⟨_,Syntax.meets h hc hd,fun n x => ?_⟩
  rw [Code.denote_meet,Set.mem_inter_iff,H,G]

include h in
theorem or (hp : Represents V P) (hq : Represents V Q) :
    Represents V (fun n x => P n x ∨ Q n x) :=
  (neg h (and h (neg h hp) (neg h hq))).congr fun _ _ => by tauto

include h in
theorem iff (hp : Represents V P) (hq : Represents V Q) :
    Represents V (fun n x => P n x ↔ Q n x) :=
  (or h (and h hp hq) (and h (neg h hp) (neg h hq))).congr fun _ _ => by tauto

include p in
theorem bit (hf : Rec f) : Represents V (fun n x => x (f n) = true) :=
  ⟨fun n => Code.bit (f n),p.recursive f hf,fun _ _ => Iff.rfl⟩

include h S p in
theorem zero (hf : Rec f) : Represents V (fun n _ => f n = 0) := by
  have H : Matrix V (fun n _ => f n = 0) := by
    have hg := p.recursive _ hf
    apply matrix h (Q := fun s => ∃ a ∈ V, ∃ b ∈ V,
      (s 0).val = pair a b ∧ pair a (s 2).val ∈ (s 1).val)
      (push ⟨_,hg⟩ (fun _ => ⟨_,h.num 0⟩))
    · first_order h
    · intro i j
      simp [push,pair_inj,h.num,mem_graph,nat_injective.eq_iff]
  have he : Code.empty.raw ∈ V :=
    S.meet_mem (a := Code.bit 0) (h.num 0) (S.neg_mem (c := Code.bit 0) (h.num 0))
  refine ⟨_,Syntax.choices h H (Syntax.constant h (S.neg_mem he)) (Syntax.constant h he),
    fun n x => ?_⟩
  by_cases hh : f n = 0 <;> simp [Syntax.choose,Code.denote,Code.denote_empty,hh]

include h S p in
theorem lt (hf : Rec f) (hg : Rec g) : Represents V (fun n _ => f n < g n) := by
  have hr : Rec (fun n => g n - f n) := by
    simpa only [Function.comp_def,Nat.unpair_pair] using
      ActualTotalRecursiveIn.sub.comp (ActualTotalRecursiveIn.pair hg hf)
  exact (neg h (zero h S p hr)).congr fun _ _ => by omega

include h S p in
theorem eq (hf : Rec f) (hg : Rec g) : Represents V (fun n _ => f n = g n) :=
  (neg h (or h (lt h S p hf hg) (lt h S p hg hf))).congr fun _ _ => by omega

include h S p in
theorem dig (hf : Rec f) (hg : Rec g) : Represents V (fun n _ => digit (f n) (g n)) := by
  have hi : Rec (fun n => L^[Rn n] (L n)) := recursiveIn_iterated_step
    (step := L) ActualTotalRecursiveIn.left
  have hd : Rec (fun n => entryBit (f n) (g n)) := by
    simpa only [Function.comp_def,L,Rn,Nat.unpair_pair] using
      ActualTotalRecursiveIn.right.comp (ActualTotalRecursiveIn.comp hi
        (ActualTotalRecursiveIn.pair hf hg))
  exact neg h (zero h S p hd)

include h S p in
theorem ex (U : ℕ → ℕ → Cantor → Prop)
    (hp : Represents V (fun n x => U (L n) (Rn n) x)) :
    Represents V (fun n x => ∃ i, U n i x) := by
  obtain ⟨a,ha,H⟩ := hp
  have hl : Canonical.left ∈ V := p.recursive _ ActualTotalRecursiveIn.left
  have T : Matrix V (fun i j => L j = i) := by
    apply matrix h (Q := fun s => ∃ a ∈ V, ∃ b ∈ V, (s 0).val = pair a b ∧
      pair b a ∈ (s 1).val) (fun _ => ⟨_,hl⟩)
    · first_order h
    · intro i j
      simp [push,pair_inj,Canonical.left,h.num,mem_graph,nat_injective.eq_iff,L,eq_comm]
  have he : Code.empty.raw ∈ V :=
    S.meet_mem (a := Code.bit 0) (h.num 0) (S.neg_mem (c := Code.bit 0) (h.num 0))
  refine ⟨_,Syntax.choices h T ha (Syntax.constant h he),fun n x => ?_⟩
  rw [Syntax.choose,Code.denote,Set.mem_iUnion]
  constructor
  · rintro ⟨j,hj⟩
    split at hj
    · rename_i he'
      subst n
      exact ⟨_,(H j x).mp hj⟩
    · simp [Code.denote_empty] at hj
  · rintro ⟨i,hi⟩
    exact ⟨Nat.pair n i,by simpa [L,Rn,H] using hi⟩

end Represents
end IU1084.Laws
end

/- LexCuts.lean -/
/-! Ground lexicographic initial segments and an everywhere decoder.
A cut is the midpoint of the cone with the indicated finite address. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace LexCuts

def below (k t : ℕ) (x : Cantor) :=
  ∃ i, (i = k ∨ i < k ∧ digit t i) ∧ x i ≠ true ∧
    ¬ ∃ j, j < i ∧ ¬ digit t j ∧ x j = true

def read (k : ℕ) (z : Cantor) :=
  ∃ t, z (Nat.pair k t) ≠ true ∧
    ¬ ∃ i, i < k ∧ (z (Nat.pair i t) = true ↔ digit t i)

theorem below_codes (h : Ground V) (S : RandomModel V) (p : Symmetry V) :
    Represents V (fun n x => below (L n) (Rn n) x) := by
  have l : Rec L := ActualTotalRecursiveIn.left
  have r : Rec Rn := ActualTotalRecursiveIn.right
  have ll : Rec (fun n => L (L n)) := ActualTotalRecursiveIn.comp l l
  have rl : Rec (fun n => Rn (L n)) := ActualTotalRecursiveIn.comp r l
  have rll : Rec (fun n => Rn (L (L n))) := ActualTotalRecursiveIn.comp r ll
  unfold below
  apply Represents.ex h S p
  apply Represents.and h
  · exact Represents.or h (Represents.eq h S p r ll)
      (Represents.and h (Represents.lt h S p r ll) (Represents.dig h S p rl r))
  apply Represents.and h (Represents.neg h (Represents.bit p r))
  apply Represents.neg h
  apply Represents.ex h S p
  exact Represents.and h (Represents.lt h S p r rl)
    (Represents.and h (Represents.neg h (Represents.dig h S p rll r)) (Represents.bit p r))

theorem read_codes (h : Ground V) (S : RandomModel V) (p : Symmetry V) :
    Represents V read := by
  have l : Rec L := ActualTotalRecursiveIn.left
  have r : Rec Rn := ActualTotalRecursiveIn.right
  have ll : Rec (fun n => L (L n)) := ActualTotalRecursiveIn.comp l l
  have rl : Rec (fun n => Rn (L n)) := ActualTotalRecursiveIn.comp r l
  unfold read
  apply Represents.ex h S p
  apply Represents.and h (Represents.neg h (Represents.bit p (ActualTotalRecursiveIn.pair l r)))
  apply Represents.neg h
  apply Represents.ex h S p
  exact Represents.and h (Represents.lt h S p r ll)
    (Represents.iff h (Represents.bit p (ActualTotalRecursiveIn.pair r rl))
      (Represents.dig h S p rl r))

theorem addr (k : ℕ) (x : Cantor) :
    ∃ t, ∀ j < k, x j = true ↔ digit t j := by
  induction k generalizing x with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih (fun i => x (i+1))
    refine ⟨Nat.pair t (x 0).toNat,?_⟩
    intro j hj
    cases j with
    | zero => cases x 0 <;> simp [digit,entryBit,Rn]
    | succ i =>
      simpa [digit,entryBit,Function.iterate_succ_apply,L,Rn] using ht i (Nat.lt_of_succ_lt_succ hj)

theorem local_test {x : Cantor} {k t : ℕ}
    (h : ∀ i < k, x i = true ↔ digit t i) : below k t x ↔ x k ≠ true := by
  constructor
  · rintro ⟨i,rfl|⟨hi,hd⟩,hx,_⟩
    · exact hx
    · exact (hx ((h _ hi).mpr hd)).elim
  · intro hx
    refine ⟨k,.inl rfl,hx,?_⟩
    rintro ⟨j,hj,hj',he⟩
    exact hj' ((h _ hj).mp he)

theorem reading {x z : Cantor} (hz : ∀ i t, z (Nat.pair i t) = true ↔ below i t x)
    (k : ℕ) : read k z ↔ x k = true := by
  constructor
  · rintro ⟨t,H,K⟩
    have h : ∀ i < k, x i = true ↔ digit t i := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro hi
        have he := (hz i t).trans (local_test fun j hj => ih j hj (hj.trans hi))
        have hn : ¬ (z (Nat.pair i t) = true ↔ digit t i) := fun e => K ⟨i,hi,e⟩
        tauto
    exact by_contra fun hn => H ((hz k t).mpr ((local_test h).mpr hn))
  · intro hx
    obtain ⟨t,h⟩ := addr k x
    refine ⟨t,fun ht => (local_test h).mp ((hz k t).mp ht) hx,?_⟩
    rintro ⟨i,hi,H⟩
    have he := (hz i t).trans (local_test fun j hj => h j (hj.trans hi))
    exact iff_not_self ((h i hi).trans (H.symm.trans he))

theorem down {x y : Cantor} {l : ℕ} (eq : ∀ i < l, y i = x i)
    (hy : y l ≠ true) (hx : x l = true) {k t : ℕ} (h : below k t x) : below k t y := by
  obtain ⟨i,hi,hn,H⟩ := h
  rcases lt_or_ge i l with hil|hil
  · refine ⟨i,hi,by rw [eq i hil]; exact hn,?_⟩
    rintro ⟨j,hj,hj',he⟩
    exact H ⟨j,hj,hj',(eq j (hj.trans hil)).symm.trans he⟩
  · have hli : l < i := lt_of_le_of_ne hil (by rintro rfl; exact hn hx)
    have hk : l < k := hli.trans_le (hi.elim le_of_eq fun h => h.1.le)
    have hd : digit t l := by_contra fun hh => H ⟨l,hli,hh,hx⟩
    refine ⟨l,.inr ⟨hk,hd⟩,hy,?_⟩
    rintro ⟨j,hj,hj',he⟩
    exact H ⟨j,hj.trans hli,hj',(eq j hj).symm.trans he⟩

theorem ordered {k t m r : ℕ} :
    (∀ x, below k t x → below m r x) ∨ (∀ x, below m r x → below k t x) := by
  by_contra! h
  obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := h
  have ne : ∃ i, x i ≠ y i := Function.ne_iff.mp (by rintro rfl; exact hy' hx)
  have he : ∀ i < Nat.find ne, x i = y i := fun i hi => not_not.mp (Nat.find_min ne hi)
  have hn := Nat.find_spec ne
  by_cases h : x (Nat.find ne) = true
  · exact hy' (down (fun i hi => (he i hi).symm) (fun e => hn (h.trans e.symm)) h hx)
  · have h' : y (Nat.find ne) = true := by
      by_contra hh
      exact hn ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hh).symm)
    exact hx' (down he h h' hy)

theorem interior {a : Code} {k t : ℕ} (h : ∀ x, x ∈ a.denote ↔ below k t x) :
    0 < fairHaar.real a.denote ∧ fairHaar.real a.denote < 1 := by
  let : Measure.IsOpenPosMeasure fairHaar := by unfold fairHaar; infer_instance
  have pos (b : Bool) : 0 < fairHaar.real (PiNat.cylinder (fun _ => b) (k+1)) := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    exact ((PiNat.isOpen_cylinder (fun _ => Bool) (fun _ => b) (k+1)).measure_pos
      fairHaar ⟨fun _ => b,PiNat.mem_cylinder_iff.mpr (fun _ _ => rfl)⟩).ne'
  constructor
  · refine (pos false).trans_le (measureReal_mono ?_)
    intro x hx
    have H := PiNat.mem_cylinder_iff.mp hx
    apply (h x).mpr
    refine ⟨k,.inl rfl,by simp [H k (Nat.lt_succ_self k)],?_⟩
    rintro ⟨j,hj,_,hj'⟩
    exact Bool.noConfusion ((H j (hj.trans (Nat.lt_succ_self k))).symm.trans hj')
  · have hp : 0 < fairHaar.real a.denoteᶜ := by
      refine (pos true).trans_le (measureReal_mono ?_)
      intro x hx hx'
      obtain ⟨i,hi,hn,_⟩ := (h _).mp hx'
      exact hn (PiNat.mem_cylinder_iff.mp hx _ (Nat.lt_succ_of_le
        (hi.elim le_of_eq fun h => h.1.le)))
    rw [measureReal_compl a.measurable,show fairHaar.real Set.univ = 1 by simp [Measure.real]] at hp
    exact sub_pos.mp hp

theorem exists_internal (h : Ground V) (S : RandomModel V) (p : Symmetry V) :
    ∃ C : Cuts, C.Internal V ∧ ∀ i, 0 < C.value i ∧ C.value i < 1 := by
  obtain ⟨B,hB,HB⟩ := below_codes h S p
  obtain ⟨D,hD,HD⟩ := read_codes h S p
  have chain (i j) : (B i).denote ⊆ (B j).denote ∨ (B j).denote ⊆ (B i).denote := by
    rcases ordered (k := L i) (t := Rn i) (m := L j) (r := Rn j) with H|H
    · exact .inl fun x hx => (HB _ _).mpr (H x ((HB _ _).mp hx))
    · exact .inr fun x hx => (HB _ _).mpr (H x ((HB _ _).mp hx))
  have dec (x) : evaluate D (evaluate B x) = x := by
    have he (i t) : evaluate B x (Nat.pair i t) = true ↔ below i t x := by
      simp only [evaluate,decide_eq_true_eq,HB,L,Rn,Nat.unpair_pair]
    funext i
    rw [Bool.eq_iff_iff]
    exact decide_eq_true_iff.trans ((HD i _).trans (reading he i))
  exact ⟨⟨B,D,chain,dec⟩,⟨hB,hD⟩,fun i => interior (HB i)⟩

end LexCuts

/-- The full 'push' field of the original LawInputs, from the shared interfaces. -/
theorem law_push (m : MeasureTables) (s : SymmetryInput) {M : ZFSet.{0}} (h : Ground M)
    (c : ℕ → Code) (hc : Coded M c) : Calibration M (law c) := by
  let S := h.stage (measureTables m s)
  obtain ⟨C,hC,hi⟩ := LexCuts.exists_internal h S (s h)
  exact C.push h m (s h) S hC hi hc

end IU1084.Laws
end

/- ReadoutLimits.lean -/
/-! Conditional masses from ground readout-prefix averages. The observation law
may be singular, and cylinders of mass zero are discarded only almost surely. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Chapter4.Eggleston hiding Cantor
open scoped Topology

namespace Conditional
variable (c : ℕ → Code)

abbrev joint := observationLaw fairHaar (evaluate c)
abbrev standard := conditionalStandard (joint c)

theorem probability : IsProbabilityMeasure (law c) :=
  ⟨by rw [law,Measure.map_apply (evaluate_measurable c) .univ,Set.preimage_univ,measure_univ]⟩

theorem first : (joint c).fst = law c := observationLaw_fst _ (evaluate_measurable _)

theorem rect {A U : Set Cantor} (ha : MeasurableSet A) (hu : MeasurableSet U) :
    (∫⁻ y in A, standard c y U ∂law c) = fairHaar ((evaluate c ⁻¹' A) ∩ U) := by
  rw [← first,conditionalStandard_rect _ ha hu]
  unfold joint observationLaw
  rw [Measure.map_apply ((evaluate_measurable c).prodMk measurable_id') (ha.prod hu)]
  rfl

def fibre (d : Cantor) := evaluate c ⁻¹' {d}

theorem supported :
    ∀ᵐ d ∂law c, ∀ᵐ x ∂standard c d, x ∈ fibre c d := by
  let E : Set (Cantor × Cantor) := {p | evaluate c p.2 = p.1}
  have he : MeasurableSet E :=
    measurableSet_eq_fun ((evaluate_measurable c).comp measurable_snd) measurable_fst
  have hz : joint c Eᶜ = 0 := by
    unfold joint observationLaw
    rw [Measure.map_apply ((evaluate_measurable c).prodMk measurable_id') he.compl]
    simp [E]
  rw [← first]
  exact (conditionalStandard_support _ he.compl hz).mono fun _ h => ae_iff.mpr h

abbrev obs := cantorPrefixObservations

theorem positive_cells (μ : Measure Cantor) [IsFiniteMeasure μ] :
    ∀ᵐ y ∂μ, ∀ n, μ.real (obs.cell n y) ≠ 0 := by
  apply ae_all_iff.mpr
  intro n
  have h : ∀ᵐ y ∂μ, ∀ a : BinaryWord n, y ∈ cantorPrefix n ⁻¹' {a} →
      μ.real (cantorPrefix n ⁻¹' {a}) ≠ 0 := by
    apply ae_all_iff.mpr
    intro a
    by_cases hz : μ (cantorPrefix n ⁻¹' {a}) = 0
    · exact (show ∀ᵐ y ∂μ, y ∉ cantorPrefix n ⁻¹' {a} from
        ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hz)).mono fun _ hn h => (hn h).elim
    · exact .of_forall fun _ _ => (ENNReal.toReal_pos hz (measure_ne_top _ _)).ne'
  exact h.mono fun y hy => hy (cantorPrefix n y) rfl

def ratio (U : Set Cantor) (n : ℕ) (y : Cantor) :=
  fairHaar.real ((evaluate c ⁻¹' obs.cell n y) ∩ U) / (law c).real (obs.cell n y)

theorem ratio_tendsto {U : Set Cantor} (hu : MeasurableSet U) :
    ∀ᵐ y ∂law c, Tendsto (fun n => ratio c U n y) atTop (𝓝 ((standard c y).real U)) := by
  let : IsProbabilityMeasure (law c) := probability c
  let f := fun y => (standard c y).real U
  have hm : Measurable fun y => standard c y U :=
    (Measure.measurable_coe hu).comp (measurable_conditionalStandard _)
  have mf : Measurable f := hm.ennreal_toReal
  have hf : Integrable f (law c) := (integrable_const (μ := law c) (1 : ℝ)).mono'
    mf.aestronglyMeasurable (.of_forall fun y => by
      rw [Real.norm_of_nonneg (show 0 ≤ f y from measureReal_nonneg)]
      exact measureReal_le_one)
  have hs : StronglyMeasurable[⨆ n,obs.filt n] f := by
    rw [obs.iSup_filt]
    exact mf.stronglyMeasurable
  have he (n y) : obs.average (law c) f n y = ratio c U n y := by
    unfold PrefixObservations.average ratio
    congr 1
    change (∫ u in obs.cell n y, (standard c u U).toReal ∂law c) = _
    rw [integral_toReal hm.aemeasurable (.of_forall fun _ => measure_lt_top _ _),
      rect c (obs.cell_measurable n y) hu]
    rfl
  filter_upwards [positive_cells (law c),hf.tendsto_ae_condExp hs] with y hy H
  exact H.congr (fun n =>
    (obs.average_condExp_eq _ _ hf _ _ (hy _)).trans (he n y))

theorem all_cuts (C : Cuts) :
    ∀ᵐ y ∂law c, (∀ n, (law c).real (obs.cell n y) ≠ 0) ∧
      ∀ i, Tendsto (fun n => ratio c (C.B i).denote n y)
        atTop (𝓝 ((standard c y).real (C.B i).denote)) := by
  let : IsProbabilityMeasure (law c) := probability c
  exact (positive_cells _).and (ae_all_iff.mpr fun i => ratio_tendsto c (C.B i).measurable)

end Conditional
end IU1084.Laws
end

/- GroundRatios.lean -/
/-! Ground conditional averages, compared without division. The two factors of
the right side are measured via the public fair splitting isomorphism. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open IU16410
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.MissingMass (split split_fair_independent split_continuous)

namespace Represents
variable (h : Ground V) (S : RandomModel V) (p : Symmetry V)

include h S p in
theorem sub {P : ℕ → Cantor → Prop} (hp : Represents V P)
    {r : ℕ → ℕ} (hr : Rec r) : Represents V (fun n x => P (r n) x) := by
  obtain ⟨f,hf,H⟩ := hp
  exact ⟨_,Compare.reindex h S p hf (p.recursive r hr),fun _ _ => H _ _⟩

include h S in
theorem diagonal {P : ℕ → ℕ → Prop} (hp : Matrix V P) :
    Represents V (fun n _ => P n n) := by
  obtain ⟨T,hT,H⟩ := hp
  have ht : Matrix V (fun i _ => P i i) := by
    apply matrix h (Q := fun s => ∃ a ∈ V, ∃ b ∈ V, (s 0).val = pair a b ∧
      pair a a ∈ (s 1).val) (fun _ => ⟨_,hT⟩)
    · first_order h
    · intro i j
      simp [push,pair_inj,h.num,H]
  have he : Code.empty.raw ∈ V :=
    S.meet_mem (a := Code.bit 0) (h.num 0) (S.neg_mem (c := Code.bit 0) (h.num 0))
  refine ⟨_,Syntax.choices h ht (Syntax.constant h (S.neg_mem he)) (Syntax.constant h he),
    fun n x => ?_⟩
  by_cases hh : P n n <;> simp [Syntax.choose,Code.denote,Code.denote_empty,hh]

end Represents

namespace Conditional
variable {c : ℕ → Code} (h : Ground V) (S : RandomModel V) (p : Symmetry V)

def pref (a : ℕ) : Set Cantor := {y | ¬ ∃ i, i < L a ∧ ¬ (y i = true ↔ digit (Rn a) i)}

include h S p in
theorem pref_codes : Represents V (fun a y => y ∈ pref a) := by
  have l : Rec L := ActualTotalRecursiveIn.left
  have r : Rec Rn := ActualTotalRecursiveIn.right
  have ll : Rec (fun n => L (L n)) := ActualTotalRecursiveIn.comp l l
  have rl : Rec (fun n => Rn (L n)) := ActualTotalRecursiveIn.comp r l
  simp only [pref,Set.mem_ofPred_eq]
  apply Represents.neg h
  apply Represents.ex h S p
  exact Represents.and h (Represents.lt h S p r ll)
    (Represents.neg h (Represents.iff h (Represents.bit p r) (Represents.dig h S p rl r)))

theorem cell_pref {y : Cantor} {a : ℕ} (hy : y ∈ pref a) :
    pref a = obs.cell (L a) y := by
  rw [InvariantsUniversality.Chapter4.Eggleston.cantorPrefixObservations_cell]
  ext x
  simp only [pref,Set.mem_ofPred_eq,not_exists,not_and,not_not] at hy ⊢
  rw [PiNat.mem_cylinder_iff]
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [Bool.eq_iff_iff (a := x i) (b := y i),hy i hi]

theorem address (n : ℕ) (y : Cantor) : ∃ a, L a = n ∧ y ∈ pref a := by
  obtain ⟨t,ht⟩ := LexCuts.addr n y
  refine ⟨Nat.pair n t,by simp [L],?_⟩
  simpa only [pref,Set.mem_ofPred_eq,not_exists,not_and,not_not,L,Rn,Nat.unpair_pair] using ht

def even (n : ℕ) : Code := Code.bit (2*n)
def odd (n : ℕ) : Code := Code.bit (2*n+1)

theorem product (a b : Code) :
    fairHaar.real ((a.pullBit even).meet (b.pullBit odd)).denote =
      fairHaar.real a.denote * fairHaar.real b.denote := by
  have he := Code.denote_pullBit (s := even) (f := fun x => (split x).1)
    (fun _ _ => Iff.rfl) a
  have ho := Code.denote_pullBit (s := odd) (f := fun x => (split x).2)
    (fun _ _ => Iff.rfl) b
  rw [Code.denote_meet,he,ho]
  change (fairHaar (split ⁻¹' (a.denote ×ˢ b.denote))).toReal = _
  rw [← Measure.map_apply split_continuous.measurable (a.measurable.prod b.measurable),
    split_fair_independent]
  change ((fairHaar.prod fairHaar) (a.denote ×ˢ b.denote)).toReal = _
  rw [Measure.prod_prod,ENNReal.toReal_mul]
  rfl

def cmp (c : ℕ → Code) (C : Cuts) (i k a : ℕ) :=
  fairHaar.real ((evaluate c ⁻¹' pref a) ∩ (C.B i).denote) <
    C.value k * (law c).real (pref a)

include h S p in
theorem ground_cmp (m : MeasureTables) {C : Cuts} (I : C.Internal V)
    (hc : Coded V c) {i k a : ℕ → ℕ} (hi : Rec i) (hk : Rec k) (ha : Rec a) :
    Represents V (fun n _ => cmp c C (i n) (k n) (a n)) := by
  obtain ⟨f,hf,H⟩ := Represents.sub h S p (pref_codes h S p) ha
  have hF (n) : (f n).denote = pref (a n) := Set.ext (H n)
  have hi' := Compare.reindex h S p I.tests (r := i) (p.recursive _ hi)
  have hk' := Compare.reindex h S p I.tests (r := k) (p.recursive _ hk)
  have ht := Syntax.compose h S p.toPullbackClosure hc hf
  have he : Coded V even := h.double
  have ho : Coded V odd := p.recursive _ (ActualTotalRecursiveIn.succ.comp
    (ActualTotalRecursiveIn.mulConst 2))
  have left := Syntax.meets h ht hi'
  have right := Syntax.meets h (Syntax.compose h S p.toPullbackClosure he hk')
    (Syntax.compose h S p.toPullbackClosure ho ht)
  apply (Represents.diagonal h S (Compare.less h m S p left right)).congr
  intro n _
  have hh := Code.denote_pullBit (s := c) (f := evaluate c) (by simp [evaluate]) (f n)
  rw [product,← Compare.law_mass,Code.denote_meet,hh,hF]
  rfl

end Conditional
end IU1084.Laws
end

/- GroundVersion.lean -/
/-! A single V-coded version of all comparisons of the conditional cut heights.
Correctness is simultaneous on a set of full observation law. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open InvariantsUniversality.InvariantChoice.FiniteSlices
open scoped Topology

namespace Conditional
variable {c : ℕ → Code} {C : Cuts}

/-- The comparison is phrased using only eventual finite-cell inequalities.
It is a total predicate even at non-generic parameters. -/
def test (c : ℕ → Code) (C : Cuts) (u : ℕ) (y : Cantor) :=
  ∃ k, C.value k < C.value (Rn u) ∧ ∃ n, ¬ ∃ a, ¬ L a < n ∧ y ∈ pref a ∧
    ¬ cmp c C (L u) k a

theorem test_codes (h : Ground V) (S : RandomModel V) (p : Symmetry V)
    (m : MeasureTables) (I : C.Internal V) (hc : Coded V c) :
    Represents V (test c C) := by
  have l : Rec L := ActualTotalRecursiveIn.left
  have r : Rec Rn := ActualTotalRecursiveIn.right
  have ll : Rec (fun n => L (L n)) := ActualTotalRecursiveIn.comp l l
  have rl : Rec (fun n => Rn (L n)) := ActualTotalRecursiveIn.comp r l
  have rll : Rec (fun n => Rn (L (L n))) := ActualTotalRecursiveIn.comp r ll
  have llll : Rec (fun n => L (L (L (L n)))) := ActualTotalRecursiveIn.comp ll ll
  unfold test
  apply Represents.ex h S p
  apply Represents.and h
  · exact Represents.diagonal h S (Compare.less h m S p
      (Compare.reindex h S p I.tests (r := Rn) (p.recursive _ r))
      (Compare.reindex h S p I.tests (r := fun n => Rn (L n)) (p.recursive _ rl)))
  apply Represents.ex h S p
  apply Represents.neg h
  apply Represents.ex h S p
  exact Represents.and h (Represents.neg h (Represents.lt h S p
    (ActualTotalRecursiveIn.comp l r) rl))
    (Represents.and h (Represents.sub h S p (pref_codes h S p) r)
      (Represents.neg h (ground_cmp h S p m I hc llll rll r)))

theorem cmp_iff {y : Cantor} (hy : ∀ n, (law c).real (obs.cell n y) ≠ 0)
    {a : ℕ} (ha : y ∈ pref a) (i k : ℕ) :
    cmp c C i k a ↔ ratio c (C.B i).denote (L a) y < C.value k := by
  have hp : 0 < (law c).real (obs.cell (L a) y) :=
    lt_of_le_of_ne measureReal_nonneg (hy _).symm
  rw [cmp,cell_pref ha,ratio,div_lt_iff₀ hp]

theorem test_iff (hi : ∀ i, 0 < C.value i ∧ C.value i < 1) {y : Cantor}
    (hy : ∀ n, (law c).real (obs.cell n y) ≠ 0)
    (ht : ∀ i, Tendsto (fun n => ratio c (C.B i).denote n y)
      atTop (𝓝 ((standard c y).real (C.B i).denote))) (u : ℕ) :
    test c C u y ↔ (standard c y).real (C.B (L u)).denote < C.value (Rn u) := by
  constructor
  · rintro ⟨k,hk,n,H⟩
    refine lt_of_le_of_lt (le_of_tendsto (ht (L u)) ?_) hk
    filter_upwards [eventually_ge_atTop n] with b hb
    obtain ⟨a,rfl,ha⟩ := address b y
    exact ((cmp_iff hy ha _ _).mp (by_contra fun hh => H ⟨a,not_lt.mpr hb,ha,hh⟩)).le
  · intro he
    obtain ⟨t,h₁,h₂⟩ := exists_between he
    obtain ⟨k,hk,hk'⟩ := C.dense t _ (measureReal_nonneg.trans_lt h₁) h₂ (hi _).2
    obtain ⟨n,hn⟩ := eventually_atTop.mp ((ht (L u)).eventually (gt_mem_nhds (h₁.trans hk)))
    refine ⟨k,hk',n,?_⟩
    rintro ⟨a,ha,ha',H⟩
    exact H ((cmp_iff hy ha' _ _).mpr (hn _ (le_of_not_gt ha)))

def Version (c : ℕ → Code) (C : Cuts) (a : ℕ → Code) (y : Cantor) :=
  ∀ i j, y ∈ (a (Nat.pair i j)).denote ↔ (standard c y).real (C.B i).denote < C.value j

theorem version (h : Ground V) (S : RandomModel V) (p : Symmetry V)
    (m : MeasureTables) (I : C.Internal V) (hi : ∀ i, 0 < C.value i ∧ C.value i < 1)
    (hc : Coded V c) :
    ∃ a, Coded V a ∧ ∀ᵐ y ∂law c, Version c C a y := by
  obtain ⟨a,ha,H⟩ := test_codes h S p m I hc
  refine ⟨a,ha,?_⟩
  filter_upwards [all_cuts c C] with y hy
  intro i j
  rw [H,test_iff hi hy.1 hy.2]
  simp only [L,Rn,Nat.unpair_pair]

end Conditional
end IU1084.Laws
end

/- FibreKernel.lean -/
/-! An everywhere measurable, everywhere supported conditional kernel.
The observation-law exceptional parameters are retained in its domain. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open InvariantsUniversality.Transport.Transfer

namespace Conditional
variable (c : ℕ → Code) (C : Cuts) (a : ℕ → Code)

def draw (y z : Cantor) : Cantor := evaluate C.D
  (fun i => decide (∀ j, y ∈ (a (Nat.pair i j)).denote → z ∈ (C.B j).denote))

theorem measurable_draw : Measurable (fun w : Cantor × Cantor => draw C a w.1 w.2) := by
  apply (evaluate_measurable C.D).comp
  apply Measurable.of_eval
  intro i
  let P (w : Cantor × Cantor) := ∀ j, w.1 ∈ (a (Nat.pair i j)).denote →
    w.2 ∈ (C.B j).denote
  have hm : MeasurableSet {w | P w} := by
    simp only [P,imp_iff_not_or,Set.ofPred_forall,Set.ofPred_or]
    exact MeasurableSet.iInter fun j =>
      (measurable_fst (a (Nat.pair i j)).measurable).compl.union
        (measurable_snd (C.B j).measurable)
  have h : Measurable (fun w => if P w then true else false) :=
    Measurable.ite hm measurable_const measurable_const
  simpa [P] using h

theorem draw_right (y) : Measurable (draw C a y) :=
  (measurable_draw C a).comp measurable_prodMk_left

theorem law_draw {y} (ha : Version c C a y) :
    fairHaar.map (draw C a y) = standard c y := by
  have eq (z) : draw C a y z = C.changeLaw fairHaar (standard c y) z := by
    unfold draw Cuts.changeLaw
    apply congrArg (evaluate C.D)
    funext i
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact forall_congr' fun j => imp_congr (ha i j) Iff.rfl
  let : NullSingletonClass fairHaar :=
    InvariantsUniversality.Chapter8.ClassHitTests.fairHaar_atomless
  calc
    _ = (uniformReal.map (C.quant fairHaar)).map (draw C a y) := by rw [C.quant_law]
    _ = uniformReal.map (C.quant (standard c y)) := by
      rw [Measure.map_map (draw_right C a y) (C.quant_measurable fairHaar)]
      apply Measure.map_congr
      filter_upwards [C.recovered fairHaar,ae_uniformReal_between] with t ht hu
      exact (eq _).trans (C.changeLaw_quant (standard c y) hu ht (measure_singleton _))
    _ = _ := C.quant_law _

def kernel (y : Cantor) := (fairHaar.map (draw C a y)).restrict (fibre c y)

theorem fibre_ms (y : Cantor) : MeasurableSet (fibre c y) :=
  evaluate_measurable c (measurableSet_singleton _)

theorem kernel_formula (y) {U} (hu : MeasurableSet U) :
    kernel c C a y U = fairHaar {z | draw C a y z ∈ U ∧ evaluate c (draw C a y z) = y} := by
  rw [kernel,Measure.restrict_apply hu,Measure.map_apply (draw_right C a y)
    (hu.inter (fibre_ms c y))]
  rfl

theorem measurable_kernel {U} (hu : MeasurableSet U) :
    Measurable (fun y => kernel c C a y U) := by
  simp_rw [kernel_formula c C a _ hu]
  have hm := measurable_draw C a
  exact measurable_measure_prodMk_left ((hm hu).inter
    (measurableSet_eq_fun ((evaluate_measurable c).comp hm) measurable_fst))

theorem kernel_eq (ha : ∀ᵐ y ∂law c, Version c C a y) :
    kernel c C a =ᵐ[law c] standard c := by
  filter_upwards [ha,supported c] with y h H
  rw [kernel,law_draw c C a h,Measure.restrict_eq_self_of_ae_mem H]

theorem integral (ha : ∀ᵐ y ∂law c, Version c C a y) (b u : Code) :
    fairHaar ((evaluate c ⁻¹' b.denote) ∩ u.denote) =
      ∫⁻ y in b.denote, kernel c C a y u.denote ∂law c := by
  rw [← rect c b.measurable u.measurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := b.denote) (kernel_eq c C a ha)] with y he
  rw [he]

theorem fibre_mass {y} {u b : Code}
    (he : ∀ x, evaluate c x = y → (x ∈ u.denote ↔ x ∈ b.denote)) :
    kernel c C a y u.denote = kernel c C a y b.denote := by
  rw [kernel,Measure.restrict_apply u.measurable,Measure.restrict_apply b.measurable]
  apply congrArg _
  exact Set.ext fun x => and_congr_left fun hx => he x hx

end Conditional
end IU1084.Laws
end

/- ConditionalCalibration.lean -/
/-! Calibration for the actual updated model, at every random parameter.
The cut matrices are evaluated there using its own graph of the parameter. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open IU16410
open InvariantsUniversality.InvariantChoice.FiniteSlices
namespace Conditional

def outside (a r : Code) := (a.neg.meet r).neg

theorem outside_mem (S : RandomModel V) {a r : Code} (ha : a.raw ∈ V) (hr : r.raw ∈ V) :
    (outside a r).raw ∈ V := S.neg_mem (S.meet_mem (S.neg_mem ha) hr)

theorem outside_inter (a r : Code) : (outside a r).denote ∩ r.denote = a.denote ∩ r.denote := by
  ext x
  simp only [outside,Code.denote,Code.denote_meet,Set.mem_inter_iff,Set.mem_compl_iff]
  tauto

theorem restrict_calibration (S : RandomModel V) (k : Calibration V μ)
    {r : Code} (hr : r.raw ∈ V) : Calibration V (μ.restrict r.denote) := by
  obtain ⟨a,ha,H,f,g,hf,hg,ac,e,he,hz,inv⟩ := k.diffuse
  refine ⟨fun x hx => k.atoms x (fun h0 => hx (by
    rw [Measure.restrict_apply' r.measurable]
    exact measure_mono_null Set.inter_subset_left h0)),
    outside a r,outside_mem S ha hr,?_,f,g,hf,hg,?_,outside e r,outside_mem S he hr,?_,?_⟩
  · ext x
    simp only [outside,Code.denote,Code.denote_meet,H,Set.mem_inter_iff,
      Set.mem_compl_iff,Set.mem_ofPred_eq,Measure.restrict_apply (measurableSet_singleton _)]
    by_cases h : x ∈ r.denote
    · simp [h,Set.singleton_inter_of_mem h]
    · simp [h,Set.singleton_inter_of_notMem h]
  · apply Measure.AbsolutelyContinuous.mk
    intro U hm h0
    have h1 := ac h0
    rw [Measure.map_apply (evaluate_measurable f) hm,
      Measure.restrict_apply ((evaluate_measurable f) hm)] at h1
    rw [Measure.map_apply (evaluate_measurable f) hm,
      Measure.restrict_apply ((evaluate_measurable f) hm),
      Measure.restrict_apply' r.measurable,Set.inter_assoc,outside_inter]
    exact measure_mono_null (Set.inter_subset_inter_right _ Set.inter_subset_left) h1
  · rw [Measure.restrict_apply' r.measurable,outside_inter]
    exact measure_mono_null Set.inter_subset_left hz
  · intro x hx hn
    simp only [outside,Code.denote,Code.denote_meet,Set.mem_compl_iff,Set.mem_inter_iff,
      not_not] at hn hx
    exact inv x (by_contra fun hh => hx ⟨hh,hn.2⟩) hn.1

variable {c a : ℕ → Code} {C : Cuts} {y : Cantor}

theorem read_matrix (h : Ground V) (p : Symmetry V) (ha : Coded V a) (hy : real y ∈ V) :
    Matrix V (fun i j => y ∈ (a (Nat.pair i j)).denote) := by
  have hl : Canonical.left ∈ V := p.recursive _ ActualTotalRecursiveIn.left
  have hr : Canonical.right ∈ V := p.recursive _ ActualTotalRecursiveIn.right
  have hv := h.evaluate a ha hy
  apply matrix h (Q := fun s => ∃ n ∈ (s 1).val, ∃ i ∈ V, ∃ j ∈ V,
    (s 0).val = pair i j ∧ pair n i ∈ (s 2).val ∧ pair n j ∈ (s 3).val ∧ n ∈ (s 4).val)
    (push ⟨_,h.infinity⟩ (push ⟨_,hl⟩ (push ⟨_,hr⟩ (fun _ => ⟨_,hv⟩))))
  · first_order h
  · intro i j
    simp only [push,pair_inj]
    constructor
    · rintro ⟨n,hn,x,_,z,_,⟨rfl,rfl⟩,hi,hj,hv'⟩
      obtain rfl := (unpair_iff i j n).mp ⟨hn,hi,hj⟩
      exact of_decide_eq_true ((mem_real _ _).mp hv')
    · intro he
      obtain ⟨hn,hi,hj⟩ := (unpair_iff i j _).mpr rfl
      exact ⟨_,hn,_,h.num i,_,h.num j,⟨rfl,rfl⟩,hi,hj,(mem_real _ _).mpr
        (decide_eq_true he)⟩

theorem coded_draw (h : Ground V) (S : RandomModel V) (p : Symmetry V)
    (I : C.Internal V) (ha : Coded V a) (hy : real y ∈ V) :
    ∃ f, Coded V f ∧ evaluate f = draw C a y := by
  have h0 : Code.empty.raw ∈ V :=
    S.meet_mem (a := Code.bit 0) (h.num 0) (S.neg_mem (c := Code.bit 0) (h.num 0))
  have H := Syntax.negs h (Syntax.choices h (read_matrix h p ha hy)
    (Syntax.negs h I.tests) (Syntax.constant h h0))
  refine ⟨_,Syntax.compose h S p.toPullbackClosure H I.decoder,?_⟩
  funext z
  rw [Syntax.compose_eval,draw]
  apply congrArg (evaluate C.D)
  funext i
  rw [Bool.eq_iff_iff]
  simp only [evaluate,decide_eq_true_eq,Syntax.choose,Code.denote,Set.mem_compl_iff,
    Set.mem_iUnion,not_exists]
  apply forall_congr'
  intro j
  by_cases h' : y ∈ (a (Nat.pair i j)).denote <;> simp [h',Code.denote,Code.denote_empty]

theorem fibre_code (h : Ground V) (S : RandomModel V)
    (hc : Coded V c) (hy : real y ∈ V) : ∃ b : Code, b.raw ∈ V ∧ b.denote = fibre c y := by
  have hm : Matrix V (fun _ j => y j = true) := by
    apply matrix h (Q := fun s => ∃ i ∈ V, ∃ j ∈ V, (s 0).val = pair i j ∧ j ∈ (s 1).val)
      (fun _ => ⟨_,hy⟩)
    · first_order h
    · intro i j
      simp [push,pair_inj,h.num,mem_real]
  let w := Syntax.choose (fun _ j => y j = true) (fun j => (c j).neg) c
  have hr : Coded V w := Syntax.choices h hm (Syntax.negs h hc) hc
  refine ⟨_,S.neg_mem (Syntax.entry h hr 0),?_⟩
  ext x
  simp only [w,Syntax.choose,Code.denote,Set.mem_compl_iff,Set.mem_iUnion,not_exists,
    fibre,Set.mem_preimage,Set.mem_singleton_iff,funext_iff]
  apply forall_congr'
  intro j
  rw [Bool.eq_iff_iff]
  cases he : y j <;> simp [evaluate,Code.denote]

theorem calibration (m : MeasureTables) (s : SymmetryInput) (pr : Preservation)
    (h : Ground V) (S : RandomModel V) (I : C.Internal V)
    (hc : Coded V c) (ha : Coded V a) (hy : y ∈ R V) :
    Calibration (S.ext y) (kernel c C a y) := by
  have W := h.extension pr S hy
  have sub := S.ground_subset hy
  let T := W.stage (measureTables m s)
  have J : C.Internal (S.ext y) := ⟨sub I.tests,sub I.decoder⟩
  obtain ⟨f,hf,he⟩ := coded_draw W T (s W) J (a := a) (sub ha) (S.self_mem hy)
  obtain ⟨b,hb,hb'⟩ := fibre_code W T (c := c) (sub hc) (S.self_mem hy)
  rw [kernel,← he,← hb']
  exact restrict_calibration T (law_push m s W f hf) hb

end Conditional
end IU1084.Laws
end

/- GroundCover.lean -/
/-! The range of a sequence in V[d] taking values in a ground set is covered
by a sequence in V. No assumption that the range itself belongs to V. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open IU16410
open IU1082.RandomOrdinal
namespace Cover

variable (h : Ground V) (S : RandomModel V) {T τ : ZFSet.{0}}

theorem labels (m : MeasureTables) (hv : Ground V) (A : RandomModel V) :
    ∃ D ∈ V, RandomOrdinal.Formula.Labels A D := by
  obtain ⟨D,hD,H⟩ := m.labels hv
  refine ⟨D,hD,fun p n z => ?_⟩
  obtain ⟨q,hq⟩ := RandomRaw.all (A.rep p) (A.ground p) (A.pos p)
  have e : q.val = p.val := (RandomRaw.raw q).symm.trans
    ((congrArg Code.raw hq).trans (A.raw p))
  have hh := H q n z
  rw [e,hq] at hh
  exact hh

set_option maxHeartbeats 3000000
open RandomOrdinal.Formula in
include h in
theorem assignments_mem (m : MeasureTables) (hT : T ∈ V) (ht : τ ∈ V) :
    assignments S T τ ∈ V := by
  obtain ⟨D,hD,HD⟩ := labels m h S
  let P := entry V S.P.carrier S.P.orderCode ZFSet.omega D T τ
  have H : (prod T ZFSet.omega).sep P ∈ V := by
    apply h.cut (h.chk.toGroundBase.prod hT h.infinity) (Q := fun s =>
      entry V (s 1).val (s 2).val (s 3).val (s 4).val (s 5).val (s 6).val (s 0).val)
      (push ⟨_,S.P.carrier_mem⟩ (push ⟨_,S.P.order_mem⟩ (push ⟨_,h.infinity⟩
        (push ⟨_,hD⟩ (push ⟨_,hT⟩ (fun _ => ⟨_,ht⟩))))))
    · unfold entry clear other test CheckFormula.Valid DecisionFormula.Member
        DecisionFormula.Witness EqFormula.Forced EqFormula.Post EqFormula.Side
      first_order h
    · exact fun _ => Iff.rfl
  suffices assignments S T τ = (prod T ZFSet.omega).sep P by rwa [this]
  refine ZFSet.ext fun z => ?_
  have e : P z ↔ z ∈ assignments S T τ :=
    entry_iff S h.table.toEqFragment hT ht HD _
  rw [mem_sep]
  exact ⟨fun hz => ⟨by
    obtain ⟨x,hx,k,hk,he,_⟩ := (e.mpr hz)
    exact mem_prod.mpr ⟨x,hx,k,hk,he⟩,e.mpr hz⟩,fun hz => e.mp hz.2⟩

open RandomOrdinal.Formula in
include h in
theorem decisions_mem (hT : T ∈ V) (ht : τ ∈ V) {x} (hx : x ∈ T) (n : ℕ) :
    decideRival S T τ x n ∈ V := by
  let P := decision V S.P.carrier S.P.orderCode T τ x (nat n)
  have H : S.P.carrier.sep P ∈ V := by
    apply h.cut S.P.carrier_mem (Q := fun s =>
      decision V (s 1).val (s 2).val (s 3).val (s 4).val (s 5).val (s 6).val (s 0).val)
      (push ⟨_,S.P.carrier_mem⟩ (push ⟨_,S.P.order_mem⟩ (push ⟨_,hT⟩
        (push ⟨_,ht⟩ (push ⟨_,h.transitive.mem_trans hx hT⟩ (fun _ => ⟨_,h.num n⟩))))))
    · unfold decision clear other test CheckFormula.Valid DecisionFormula.Member
        DecisionFormula.Witness EqFormula.Forced EqFormula.Post EqFormula.Side
      first_order h
    · exact fun _ => Iff.rfl
  suffices decideRival S T τ x n = S.P.carrier.sep P by rwa [this]
  refine ZFSet.ext fun z => ?_
  have e (hz : z ∈ S.P.carrier) : P z ↔ z ∈ decideRival S T τ x n :=
    decision_iff S h.table.toEqFragment hT ht x n ⟨z,hz⟩
  rw [mem_sep]
  exact ⟨fun hz => ⟨(mem_sep.mp hz).1,(e (mem_sep.mp hz).1).mpr hz⟩,
    fun hz => (e hz.1).mp hz.2⟩

include h in
theorem listed (hT : T ∈ V) (ht : τ ∈ V) (hn : HereditaryName S.P τ)
    {d : Cantor} (hd : d ∈ R V) {x} (hx : x ∈ T) {n : ℕ}
    (H : ∀ z, pair z (nat n) ∈ val S.P (S.G d) τ ↔ z = x) :
    ∃ i, pair x (nat i) ∈ assignments S T τ := by
  have G := S.generic hd
  have e (y) (hy : y ∈ T) := (mem_val_iff S (h.truth S.P) G ht hn
    (h.transitive.mem_trans hy hT) n).symm.trans (H y)
  obtain ⟨p,hp,r,hpr,hr⟩ := (e x hx).mpr rfl
  obtain ⟨q,hq,hq'⟩ := G.meets (decisions_mem h S hT ht hx n) sep_subset
    (decide_dense S T τ x n)
  obtain ⟨_,_,⟨y,hy,hne,hy'⟩|clear⟩ := mem_sep.mp hq'
  · exact (hne ((e y hy).mp ⟨q,hq,hy'⟩)).elim
  obtain ⟨s,_,hsp,hsq⟩ := G.directed hp hq
  obtain ⟨k,hk⟩ := Dyadic.exists_majority (S.rep s).measurable (S.pos s)
  exact ⟨_,(mem_assignments S).mpr ⟨hx,n,k,rfl,s,hk,⟨r,S.P.trans hsp hpr,hr⟩,
    fun u hu => clear u (S.P.trans hu hsq)⟩⟩

theorem functional {x y : ZFSet.{0}} {n : ℕ}
    (hx : pair x (nat n) ∈ assignments S T τ)
    (hy : pair y (nat n) ∈ assignments S T τ) : x = y := by
  obtain ⟨_,i,j,hij,hx'⟩ := (mem_assignments S).mp hx
  obtain ⟨hy,a,b,hab,hy'⟩ := (mem_assignments S).mp hy
  obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp (nat_injective (hij.symm.trans hab))
  exact assigned_unique S hy hx' hy'

end Cover
end IU1084.Laws
end

/- CodeCover.lean -/
/-! Ground code reservoir and simultaneous selection of ground terms
for all children of an extension join. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open IU16410
open IU1082.RandomOrdinal

namespace Cover
variable {W T : ZFSet.{0}} (h : Ground V)

/-- A positive code, or the child of a positive complement. The natural
numbers are excluded from the second test because they are atomic codes. -/
def book (V : ZFSet.{0}) :=
  RandomRaw.carrier V ∪ (sUnion (sUnion (RandomRaw.carrier V))).sep
    (fun x => pair (nat 0) x ∈ RandomRaw.carrier V ∧ pair (nat 0) x ∉ ZFSet.omega)

include h in
theorem book_mem (m : MeasureTables) : book V ∈ V := by
  have hc := m.positive h
  apply h.chk.toGroundBase.union hc
  apply h.cut (h.union (h.union hc)) (Q := fun s =>
    pair (s 1).val (s 0).val ∈ (s 2).val ∧ pair (s 1).val (s 0).val ∉ (s 3).val)
    (push ⟨_,h.num 0⟩ (push ⟨_,hc⟩ (fun _ => ⟨_,h.infinity⟩)))
  · first_order h
  · exact fun _ => Iff.rfl

theorem genuine {z} (hz : z ∈ book V) : ∃ c : Code, c.raw = z := by
  rcases mem_union.mp hz with h₁|h₂
  · obtain ⟨c,hc,_⟩ := (mem_sep.mp h₁).2
    exact ⟨_,hc⟩
  · obtain ⟨_,hp,hn⟩ := mem_sep.mp h₂
    obtain ⟨c,hc,_⟩ := (mem_sep.mp hp).2
    cases c with
    | bit n => exact (hn (hc ▸ (show (Code.bit n).raw ∈ ZFSet.omega from nat_omega _))).elim
    | neg a => exact ⟨a,(pair_inj.mp hc).2⟩
    | join f => exact (Nat.one_ne_zero (nat_injective (pair_inj.mp hc).1)).elim

include h in
theorem registered {a : Code} (ha : a.raw ∈ V) : a.raw ∈ book V := by
  apply mem_union.mpr
  by_cases hz : fairHaar a.denote = 0
  · have hn : fairHaar a.neg.denote ≠ 0 := by
      rw [Code.denote,measure_compl a.measurable (measure_ne_top _ _),hz,measure_univ]
      simp
    have hp : pair (nat 0) a.raw ∈ RandomRaw.carrier V :=
      mem_sep.mpr ⟨h.chk.toGroundBase.pair (h.num 0) ha,a.neg,rfl,hn⟩
    refine .inr (mem_sep.mpr ⟨right_mem hp,hp,?_⟩)
    intro hw
    obtain ⟨n,he⟩ := (omega_iff _).mp hw
    have hh : Code.bit n = a.neg := Code.raw_injective he
    contradiction
  · exact .inl (mem_sep.mpr ⟨ha,_,rfl,hz⟩)

include h in
theorem reverse_graph {f : ℕ → ZFSet.{0}} (hf : graph f ∈ V) :
    ∃ A ∈ V, ∀ i z, pair z (nat i) ∈ A ↔ z = f i := by
  have hm (i) := h.right (h.transitive.mem_trans ((mem_graph f i _).mpr rfl) hf)
  obtain ⟨R,hR,H⟩ := h.replacement (P := fun i y => ∃ a ∈ V,
    pair i a ∈ graph f ∧ y = pair a i) (Q := fun s =>
      ∃ a ∈ V, pair (s 1).val a ∈ (s 2).val ∧ (s 0).val = pair a (s 1).val)
    (fun _ => ⟨_,hf⟩) (by first_order h) (fun _ _ => Iff.rfl) _ h.infinity (by
      intro x hx
      obtain ⟨i,rfl⟩ := (omega_iff _).mp hx
      exact ⟨_,h.chk.toGroundBase.pair (hm i) (h.num i),⟨_,hm i,(mem_graph _ _ _).mpr rfl,rfl⟩,
        by rintro _ _ ⟨a,_,ha,rfl⟩; rw [(mem_graph _ _ _).mp ha]⟩)
  refine ⟨_,hR,fun i z => ?_⟩
  constructor
  · intro hz
    obtain ⟨j,hj,a,_,ha,he⟩ := (H _ (h.transitive.mem_trans hz hR)).mp hz
    obtain ⟨rfl,rfl⟩ := pair_inj.mp he
    exact ((mem_graph _ _ _).mp ha).symm
  · rintro rfl
    exact (H _ (h.chk.toGroundBase.pair (hm i) (h.num i))).mpr
      ⟨_,nat_omega i,_,hm i,(mem_graph _ _ _).mpr rfl,rfl⟩

include h in
theorem complete (A : ZFSet.{0}) (ha : A ∈ V)
    (hT : T ∈ V) (z : ZFSet.{0}) (hz : z ∈ T)
    (hu : ∀ i x y, pair x (nat i) ∈ A → pair y (nat i) ∈ A → x = y) :
    ∃ f, graph f ∈ V ∧ (∀ i, f i ∈ T) ∧ ∀ i x, x ∈ T → pair x (nat i) ∈ A → f i = x := by
  let R (i x : ZFSet.{0}) := x ∈ T ∧ (pair x i ∈ A ∨ (¬ ∃ u ∈ T, pair u i ∈ A) ∧ x = z)
  have H (n : ℕ) : ∃! x, R (nat n) x := by
    by_cases hh : ∃ u ∈ T, pair u (nat n) ∈ A
    · obtain ⟨u,hu',hu''⟩ := hh
      refine ⟨u,⟨hu',.inl hu''⟩,fun y hy => ?_⟩
      exact hu n _ _ (hy.2.resolve_right fun h => h.1 ⟨u,hu',hu''⟩) hu''
    · exact ⟨z,⟨hz,.inr ⟨hh,rfl⟩⟩,fun y hy =>
        (hy.2.resolve_left fun hy' => hh ⟨y,hy.1,hy'⟩).2⟩
  choose f Hf uniq using H
  have hm (i) := h.transitive.mem_trans (Hf i).1 hT
  refine ⟨f,?_,fun i => (Hf i).1,fun i x hx hp => (uniq i x ⟨hx,.inl hp⟩).symm⟩
  apply h.formGraph _ (P := fun i e => ∃ x ∈ V, e = pair i x ∧ R i x)
  · apply h.replacement (Q := fun s => ∃ x ∈ V, (s 0).val = pair (s 1).val x ∧
      x ∈ (s 2).val ∧ (pair x (s 1).val ∈ (s 3).val ∨
        (¬ ∃ u ∈ (s 2).val, pair u (s 1).val ∈ (s 3).val) ∧ x = (s 4).val))
      (push ⟨_,hT⟩ (push ⟨_,ha⟩ (fun _ => ⟨_,h.transitive.mem_trans hz hT⟩)))
    · first_order h
    · exact fun _ _ => Iff.rfl
  · exact hm
  · intro n e _
    exact ⟨by rintro ⟨x,_,rfl,hx⟩; rw [uniq n x hx],by rintro rfl; exact ⟨_,hm n,rfl,Hf n⟩⟩

include h in
theorem cover (m : MeasureTables) (S : RandomModel V) {d} (hd : d ∈ R V)
    (w : Ground (S.ext d)) {f : ℕ → ZFSet.{0}} (hf : graph f ∈ S.ext d)
    (ht : ∀ i, f i ∈ book V) :
    ∃ u, Coded V u ∧ ∀ i, ∃ k, (u k).raw = f i := by
  obtain ⟨A,hA,H⟩ := reverse_graph w hf
  obtain ⟨τ,hτ,hn,rfl⟩ := (mem_extension _ _ _).mp hA
  have hr := book_mem h m
  have ha := assignments_mem h S m hr hτ
  obtain ⟨g,hg,Hg,hu⟩ := complete h _ ha hr _ (ht 0)
    (fun _ _ _ => functional S)
  choose u he using fun i => genuine (Hg i)
  refine ⟨u,by simpa only [Coded,he] using hg,fun i => ?_⟩
  obtain ⟨k,hk⟩ := listed h S hr hτ hn hd (ht i) (H i)
  exact ⟨k,(he k).trans (hu k _ (ht i) hk)⟩

end Cover
end IU1084.Laws
end

/- RangeBits.lean -/
/-! A dynamic enumeration in the extension becomes a ground enumeration
and one ground-coded selector, evaluated at the actual generating real. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open IU16410
namespace Cover

variable {T J W : ZFSet.{0}} {b : ℕ → Code}

theorem select (w : Ground W) (ht : T ∈ W) (hj : J ∈ W) (hb : Coded W b)
    (hp : ∀ i, ∃ t ∈ T, pair (b i).raw t ∈ J) :
    ∃ f, graph f ∈ W ∧ ∀ i, f i ∈ T ∧ pair (b i).raw (f i) ∈ J := by
  let B := graph fun i => (b i).raw
  let Q (O T B J e : ZFSet.{0}) := ∃ n ∈ O, ∃ i ∈ O, ∃ t ∈ T,
    e = pair (pair n i) t ∧ ∃ x ∈ W, pair i x ∈ B ∧ pair x t ∈ J
  let X := prod (prod ZFSet.omega ZFSet.omega) T
  let A := X.sep (Q ZFSet.omega T B J)
  have hA : A ∈ W := by
    apply w.cut (w.chk.toGroundBase.prod (w.chk.toGroundBase.prod w.infinity w.infinity) ht)
      (Q := fun s => Q (s 1).val (s 2).val (s 3).val (s 4).val (s 0).val)
      (push ⟨_,w.infinity⟩ (push ⟨_,ht⟩ (push ⟨B,hb⟩ (fun _ => ⟨_,hj⟩))))
    · unfold Q
      first_order w
    · exact fun _ => Iff.rfl
  have e (n i t) : pair (pair (nat n) (nat i)) t ∈ A ↔
      t ∈ T ∧ pair (b i).raw t ∈ J := by
    constructor
    · intro h
      obtain ⟨_,a,_,j,_,r,hr,he,x,_,hx,hx'⟩ := mem_sep.mp h
      obtain ⟨e,rfl⟩ := pair_inj.mp he
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      obtain rfl := (mem_graph _ _ _).mp hx
      exact ⟨hr,hx'⟩
    · rintro ⟨h,h'⟩
      exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨nat_omega _,nat_omega _⟩,h⟩,
        _,nat_omega _,_,nat_omega _,_,h,rfl,_,Syntax.entry w hb i,(mem_graph _ _ _).mpr rfl,h'⟩
  obtain ⟨s,hs,H⟩ := Choice.choice w A hA (fun n i => by
    obtain ⟨t,ht',h⟩ := hp i
    exact ⟨t,(e n i t).mpr ⟨ht',h⟩⟩)
  exact ⟨s 0,w.right (w.transitive.mem_trans
    ((mem_graph (fun n => graph (s n)) 0 _).mpr rfl) hs),fun i => (e 0 i _).mp (H _ _)⟩

theorem mark (w : Ground W) {f : ℕ → ZFSet.{0}} (hf : graph f ∈ W)
    {u} (hu : Coded W u) : ∃ z, real z ∈ W ∧ ∀ k, z k = true ↔ ∃ i, (u k).raw = f i := by
  let z : Cantor := fun k => decide (∃ i, (u k).raw = f i)
  refine ⟨z,?_,fun _ => decide_eq_true_iff⟩
  apply w.buildReal z (Q := fun s => ∃ t ∈ W, pair (s 0).val t ∈ (s 1).val ∧
    ∃ i ∈ (s 2).val, pair i t ∈ (s 3).val)
    (push ⟨_,hu⟩ (push ⟨_,w.infinity⟩ (fun _ => ⟨_,hf⟩)))
  · first_order w
  · intro k
    change (∃ t ∈ W, pair (nat k) t ∈ graph (fun i => (u i).raw) ∧
      ∃ i ∈ ZFSet.omega, pair i t ∈ graph f) ↔ _
    simp only [z,decide_eq_true_eq,mem_graph]
    constructor
    · rintro ⟨t,_,rfl,i,hi,h⟩
      obtain ⟨n,rfl⟩ := (omega_iff _).mp hi
      exact ⟨n,((mem_graph _ _ _).mp h).symm⟩
    · rintro ⟨i,h⟩
      exact ⟨_,Syntax.entry w hu k,rfl,_,nat_omega i,(mem_graph _ _ _).mpr h.symm⟩

theorem selected (m : MeasureTables) (h : Ground V) (S : RandomModel V) {d} (hd : d ∈ R V)
    (w : Ground (S.ext d)) (hj : J ∈ S.ext d) (hb : Coded (S.ext d) b)
    (hp : ∀ i, ∃ t ∈ book V, pair (b i).raw t ∈ J) :
    ∃ a u, Coded V a ∧ Coded V u ∧
      (∀ i, ∃ k, d ∈ (a k).denote ∧ pair (b i).raw (u k).raw ∈ J) ∧
      (∀ k, d ∈ (a k).denote → ∃ i, pair (b i).raw (u k).raw ∈ J) := by
  obtain ⟨f,hf,H⟩ := select w (S.ground_subset hd (book_mem h m)) hj hb hp
  obtain ⟨u,hu,K⟩ := cover h m S hd w hf (fun i => (H i).1)
  obtain ⟨z,hz,Hz⟩ := mark w hf (u := u) (S.ground_subset hd hu)
  obtain ⟨a,ha,rfl⟩ := from_bits h S hd hz
  have eq (k) : d ∈ (a k).denote ↔ ∃ i, (u k).raw = f i := decide_eq_true_iff.symm.trans (Hz k)
  refine ⟨a,u,ha,hu,fun i => ?_,fun k hk => ?_⟩
  · obtain ⟨k,e⟩ := K i
    exact ⟨k,(eq k).mpr ⟨i,e⟩,e.symm ▸ (H i).2⟩
  · obtain ⟨i,e⟩ := (eq k).mp hk
    exact ⟨i,e.symm ▸ (H i).2⟩

end Cover
end IU1084.Laws
end

/- FibreRules.lean -/
/-! An internal certificate of syntactic compilation, formed in the actual
extension. The child relation occurs positively. A guarded join names every
child by an active term and uses no active terms of any other kind. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open IU16410

namespace ProofTable

def term (W P O Z I a b e : ZFSet.{0}) :=
  ∃ r ∈ W, pair a r ∈ P ∧ ∃ s ∈ W, Canonical.stepSpec W O Z (pair Z r) (pair Z b) s ∧
    e = pair Z (pair I s)

def forward (W T P Y O Z I F g f : ZFSet.{0}) :=
  ∀ i ∈ O, ∃ j ∈ O, ∃ a ∈ T, ∃ b ∈ T, ∃ x ∈ W, ∃ e ∈ W,
    pair i x ∈ g ∧ pair j e ∈ f ∧ term W P O Z I a b e ∧ pair a I ∈ Y ∧ pair x b ∈ F

def backward (W T P Y O Z I F g f : ZFSet.{0}) :=
  ∀ j ∈ O, ∃ a ∈ T, ∃ b ∈ T, ∃ e ∈ W, pair j e ∈ f ∧ term W P O Z I a b e ∧
    (pair a I ∈ Y → ∃ i ∈ O, ∃ x ∈ W, pair i x ∈ g ∧ pair x b ∈ F)

def rule (W T P Y O Z I F u v : ZFSet.{0}) :=
  (u ∈ O ∧ u = v) ∨ (u ∉ O ∧ v ∉ O ∧
    ((∃ x ∈ W, ∃ b ∈ T, u = pair Z x ∧ v = pair Z b ∧ pair x b ∈ F) ∨
      ∃ g ∈ W, ∃ f ∈ W, u = pair I g ∧ v = pair I f ∧
        forward W T P Y O Z I F g f ∧ backward W T P Y O Z I F g f))

def sound (W A T P Y O Z I F : ZFSet.{0}) :=
  ∀ e ∈ F, ∃ u ∈ A, ∃ v ∈ T, e = pair u v ∧ rule W T P Y O Z I F u v

def valid (W A T P Y O Z I e : ZFSet.{0}) :=
  ∃ F ∈ W, e ∈ F ∧ sound W A T P Y O Z I F

variable {W A T P Y O Z I F J u v : ZFSet.{0}}

theorem mono (sub : F ⊆ J) (H : rule W T P Y O Z I F u v) :
    rule W T P Y O Z I J u v := by
  rcases H with H|⟨h,hv,⟨x,hx,b,hb,h₁,h₂,h₃⟩|⟨g,hg,f,hf,h₁,h₂,U,D⟩⟩
  · exact .inl H
  · exact .inr ⟨h,hv,.inl ⟨x,hx,b,hb,h₁,h₂,sub h₃⟩⟩
  refine .inr ⟨h,hv,.inr ⟨g,hg,f,hf,h₁,h₂,fun i hi => ?_,fun j hj => ?_⟩⟩
  · obtain ⟨j,hj,a,ha,b,hb,x,hx,e,he,hg',hf',ht,hy,H⟩ := U i hi
    exact ⟨j,hj,a,ha,b,hb,x,hx,e,he,hg',hf',ht,hy,sub H⟩
  · obtain ⟨a,ha,b,hb,e,he,hf',ht,hh⟩ := D j hj
    refine ⟨a,ha,b,hb,e,he,hf',ht,fun hy => ?_⟩
    obtain ⟨i,hi,x,hx,hh',H⟩ := hh hy
    exact ⟨i,hi,x,hx,hh',sub H⟩

set_option maxHeartbeats 5000000 in
theorem fixed (w : Ground W) (ha : A ∈ W) (ht : T ∈ W) (hp : P ∈ W) (hy : Y ∈ W) :
    ∃ J ∈ W, sound W A T P Y ZFSet.omega (nat 0) (nat 1) J ∧
      ∀ u ∈ A, ∀ v ∈ T, rule W T P Y ZFSet.omega (nat 0) (nat 1) J u v → pair u v ∈ J := by
  let J := (prod A T).sep (valid W A T P Y ZFSet.omega (nat 0) (nat 1))
  have hj : J ∈ W := by
    apply w.cut (w.chk.toGroundBase.prod ha ht) (Q := fun s =>
      valid W (s 1).val (s 2).val (s 3).val (s 4).val (s 5).val (s 6).val (s 7).val (s 0).val)
      (push ⟨_,ha⟩ (push ⟨_,ht⟩ (push ⟨_,hp⟩ (push ⟨_,hy⟩ (push ⟨_,w.infinity⟩
        (push ⟨_,w.num 0⟩ (fun _ => ⟨_,w.num 1⟩)))))))
    · unfold valid sound rule forward backward term Canonical.stepSpec
      first_order w
    · exact fun _ => Iff.rfl
  have good : sound W A T P Y ZFSet.omega (nat 0) (nat 1) J := by
    intro e he
    obtain ⟨_,F,hF,hf,H⟩ := mem_sep.mp he
    obtain ⟨u,hu,v,hv,rfl,hr⟩ := H _ hf
    refine ⟨u,hu,v,hv,rfl,mono (F := F) ?_ hr⟩
    intro z hz
    obtain ⟨a,ha',b,hb,rfl,_⟩ := H _ hz
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨ha',hb⟩,F,hF,hz,H⟩
  refine ⟨J,hj,good,fun u hu v hv hr => ?_⟩
  have hm := w.chk.toGroundBase.pair (w.transitive.mem_trans hu ha) (w.transitive.mem_trans hv ht)
  have sub : J ⊆ insert (pair u v) J := fun _ => mem_insert_of_mem _
  refine mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hu,hv⟩,_,w.insertMem hm hj,mem_insert _ _,?_⟩
  intro e he
  rcases mem_insert_iff.mp he with rfl|he
  · exact ⟨u,hu,v,hv,rfl,mono sub hr⟩
  obtain ⟨x,hx,b,hb,rfl,H⟩ := good _ he
  exact ⟨x,hx,b,hb,rfl,mono sub H⟩

end ProofTable
end IU1084.Laws
end

/- FibreSound.lean -/
/-! Soundness is external and pointwise. The source point need not belong
to the extension, and there is no measure-zero exception in this argument. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

namespace ProofTable
open Cover

structure Context (V W : ZFSet.{0}) (c : ℕ → Code) (d : Cantor) where
  w : Ground W
  t : book V ∈ W
  P : ZFSet.{0}
  p : P ∈ W
  code : SyntaxRecursion (graph fun i => (c i).raw) (book V) P
  Y : ZFSet.{0}
  y : Y ∈ W
  yes : ∀ a : Code, a.raw ∈ book V → (pair a.raw (nat 1) ∈ Y ↔ d ∈ a.denote)

variable {W A J : ZFSet.{0}} {c : ℕ → Code} {d x : Cantor}

theorem neg_not_num (a : Code) : a.neg.raw ∉ ZFSet.omega := by
  intro hn
  obtain ⟨n,h⟩ := (omega_iff _).mp hn
  have e : Code.bit n = a.neg := Code.raw_injective h
  contradiction

theorem join_not_num (a : ℕ → Code) : (Code.join a).raw ∉ ZFSet.omega := by
  intro hn
  obtain ⟨n,h⟩ := (omega_iff _).mp hn
  have e : Code.bit n = Code.join a := Code.raw_injective h
  contradiction

theorem join_shape {b : Code} {v : ZFSet.{0}} (hn : b.raw ∉ ZFSet.omega)
    (he : b.raw = pair (nat 1) v) :
    ∃ f, b = Code.join f ∧ v = graph (fun n => (f n).raw) := by
  cases b with
  | bit i => exact (hn (nat_omega i)).elim
  | neg b => exact (Nat.zero_ne_one (nat_injective (pair_inj.mp he).1)).elim
  | join b => exact ⟨b,rfl,(pair_inj.mp he).2.symm⟩

namespace Context
variable (E : Context V W c d)

theorem term_iff {a b : Code} (ha : a.raw ∈ book V) (hb : b.raw ∈ book V) (e : ZFSet.{0}) :
    term W E.P ZFSet.omega (nat 0) (nat 1) a.raw b.raw e ↔
      e = ((a.pullBit c).meet b).raw := by
  obtain ⟨r,hr⟩ := E.code.total _ ha
  have hm := E.w.right (E.w.transitive.mem_trans hr E.p)
  have h₁ := E.w.chk.toGroundBase.pair (E.w.num 0) hm
  have h₂ := E.w.chk.toGroundBase.pair (E.w.num 0) (E.w.transitive.mem_trans hb E.t)
  have hh : ((a.pullBit c).meet b).raw = pair (nat 0) (pair (nat 1)
      (graph fun i => if i = 0 then pair (nat 0) r else pair (nat 0) b.raw)) := by
    rw [E.code.exact a r hr]
    simp only [Code.meet,Code.raw,apply_ite Code.raw]
  rw [hh]
  constructor
  · rintro ⟨r',_,hr',s,hs,H,rfl⟩
    have he := (E.code.exact a _ hr').trans (E.code.exact a _ hr).symm
    subst r'
    rw [(Canonical.step_iff E.w h₁ h₂ hs).mp H]
  · rintro rfl
    exact ⟨r,hm,hr,_,E.w.step h₁ h₂,(Canonical.step_iff E.w h₁ h₂ (E.w.step h₁ h₂)).mpr rfl,rfl⟩

theorem term_at {a b e : Code} (ha : a.raw ∈ book V) (hb : b.raw ∈ book V)
    (he : term W E.P ZFSet.omega (nat 0) (nat 1) a.raw b.raw e.raw)
    (hx : evaluate c x = d) :
    x ∈ e.denote ↔ pair a.raw (nat 1) ∈ E.Y ∧ x ∈ b.denote := by
  rw [Code.raw_injective ((E.term_iff ha hb _).mp he),Code.denote_meet,
    Code.denote_pullBit (s := c) (f := evaluate c) (by simp [evaluate]),
    Set.mem_inter_iff,Set.mem_preimage,hx,E.yes _ ha]

abbrev ok (A J : ZFSet.{0}) := sound W A (book V) E.P E.Y ZFSet.omega (nat 0) (nat 1) J

theorem correct (H : E.ok A J) (hx : evaluate c x = d) {a b : Code} (hp : pair a.raw b.raw ∈ J) :
    x ∈ a.denote ↔ x ∈ b.denote := by
  induction a generalizing b with
  | bit n =>
    obtain ⟨u,_,v,_,he,hr⟩ := H _ hp
    obtain ⟨rfl,rfl⟩ := pair_inj.mp he
    rcases hr with ⟨_,e⟩|⟨h,_⟩
    · rw [Code.raw_injective e]
    · exact (h (nat_omega n)).elim
  | neg a ih =>
    obtain ⟨u,_,v,_,he,hr⟩ := H _ hp
    obtain ⟨rfl,rfl⟩ := pair_inj.mp he
    rcases hr with ⟨_,e⟩|⟨_,_,⟨r,_,t,ht,hg,hf,H'⟩|⟨g,_,f,_,hg,_⟩⟩
    · rw [Code.raw_injective e]
    · obtain rfl := (pair_inj.mp hg).2
      obtain ⟨z,rfl⟩ := genuine ht
      have eq : b = z.neg := Code.raw_injective hf
      rw [eq,Code.denote,Code.denote,Set.mem_compl_iff,Set.mem_compl_iff,ih H']
    · exact (Nat.zero_ne_one (nat_injective (pair_inj.mp hg).1)).elim
  | join a ih =>
    obtain ⟨u,_,v,_,he,hr⟩ := H _ hp
    obtain ⟨rfl,rfl⟩ := pair_inj.mp he
    rcases hr with ⟨_,e⟩|⟨_,hb,⟨r,_,t,_,hg,_⟩|⟨g,_,f,_,hg,hf,H₁,H₂⟩⟩
    · rw [Code.raw_injective e]
    · exact (Nat.one_ne_zero (nat_injective (pair_inj.mp hg).1)).elim
    · obtain rfl := (pair_inj.mp hg).2
      obtain ⟨b,rfl,rfl⟩ := join_shape hb hf
      rw [Code.denote,Code.denote,Set.mem_iUnion,Set.mem_iUnion]
      constructor
      · rintro ⟨i,hi⟩
        obtain ⟨j,hj,r,hr,t,ht,q,_,e,_,hq,he,H',hy,hj'⟩ := H₁ _ (nat_omega i)
        obtain ⟨k,rfl⟩ := (omega_iff _).mp hj
        obtain ⟨r',rfl⟩ := genuine hr
        obtain ⟨t',rfl⟩ := genuine ht
        obtain rfl := (mem_graph _ _ _).mp hq
        obtain rfl := (mem_graph _ _ _).mp he
        exact ⟨k,(E.term_at hr ht H' hx).mpr ⟨hy,(ih i hj').mp hi⟩⟩
      · rintro ⟨j,hj⟩
        obtain ⟨r,hr,t,ht,e,_,he,H',hy⟩ := H₂ _ (nat_omega j)
        obtain ⟨r',rfl⟩ := genuine hr
        obtain ⟨t',rfl⟩ := genuine ht
        obtain rfl := (mem_graph _ _ _).mp he
        obtain ⟨H₃,H₄⟩ := (E.term_at hr ht H' hx).mp hj
        obtain ⟨i,hi,q,_,hq,hj'⟩ := hy H₃
        obtain ⟨k,rfl⟩ := (omega_iff _).mp hi
        obtain rfl := (mem_graph _ _ _).mp hq
        exact ⟨k,(ih k hj').mpr H₄⟩

end Context
end ProofTable
end IU1084.Laws
end

/- FibreRepresentative.lean -/
/-! Existence of a ground representative on the full readout fibre, for
each genuine raw Borel code in the specified random extension. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

namespace ProofTable
open Cover

variable {A J : ZFSet.{0}} {c : ℕ → Code} {d : Cantor}
variable (m : MeasureTables) (h : Ground V) (S : RandomModel V) (p : PullbackClosure V)
  (hd : d ∈ R V) (hc : Coded V c)

include m h S p hd hc in
theorem context (w : Ground (S.ext d)) : Nonempty (Context V (S.ext d) c d) := by
  obtain ⟨P,hp,H⟩ := p.syntaxGraph c hc _ (book_mem h m) (fun _ hz => genuine hz)
  have ht := S.ground_subset hd (book_mem h m)
  obtain ⟨B,hB,hb,tr⟩ := transitiveCover w.auxForcing w.chk ht
  obtain ⟨Y,hy,HY⟩ := Raw.table w (S.self_mem hd) hB tr
  exact ⟨⟨w,ht,P,S.ground_subset hd hp,H,Y,hy,fun a ha => (HY a (tr _ hb _ ha)).1⟩⟩

theorem trans_right {x y : ZFSet.{0}} (ht : A.IsTransitive) (hp : pair x y ∈ A) : y ∈ A :=
  ht.mem_trans (mem_pair.mpr (Or.inr rfl) : y ∈ ({x,y} : ZFSet))
    (ht.mem_trans (mem_pair.mpr (Or.inr rfl)) hp)

namespace Context
variable (E : Context V (S.ext d) c d)

def closed (A J : ZFSet.{0}) :=
  ∀ u ∈ A, ∀ v ∈ book V, rule (S.ext d) (book V) E.P E.Y ZFSet.omega (nat 0) (nat 1) J u v →
    pair u v ∈ J

include m h p hd hc in
theorem join_step (hj : J ∈ S.ext d) (H : E.closed S A J)
    {f : ℕ → Code} (hf : (Code.join f).raw ∈ A) (hf' : Coded (S.ext d) f)
    (Hf : ∀ i, ∃ v ∈ book V, pair (f i).raw v ∈ J) :
    ∃ v ∈ book V, pair (Code.join f).raw v ∈ J := by
  obtain ⟨a,b,ha,hb,U,D⟩ := selected m h S hd E.w hj hf' Hf
  let g (k) := ((a k).pullBit c).meet (b k)
  have hg : Coded V g := Syntax.meets h (Syntax.compose h S p hc ha) hb
  have H₀ := registered h (Syntax.joins h hg)
  have h₁ (k) := registered h (Syntax.entry h ha k)
  have h₂ (k) := registered h (Syntax.entry h hb k)
  have h₃ (k) : term (S.ext d) E.P ZFSet.omega (nat 0) (nat 1)
      (a k).raw (b k).raw (g k).raw := (E.term_iff (h₁ k) (h₂ k) _).mpr rfl
  refine ⟨_,H₀,H _ hf _ H₀ (.inr ⟨join_not_num f,join_not_num g,.inr
    ⟨_,hf',_,S.ground_subset hd hg,rfl,rfl,?_,?_⟩⟩)⟩
  · intro i hi
    obtain ⟨n,rfl⟩ := (omega_iff _).mp hi
    obtain ⟨k,hk,hk'⟩ := U n
    exact ⟨_,nat_omega k,_,h₁ k,_,h₂ k,_,Syntax.entry E.w hf' n,
      _,S.ground_subset hd (Syntax.entry h hg k),(mem_graph _ _ _).mpr rfl,(mem_graph _ _ _).mpr rfl,
      h₃ k,(E.yes _ (h₁ k)).mpr hk,hk'⟩
  · intro j hj'
    obtain ⟨k,rfl⟩ := (omega_iff _).mp hj'
    refine ⟨_,h₁ k,_,h₂ k,_,S.ground_subset hd (Syntax.entry h hg k),
      (mem_graph _ _ _).mpr rfl,h₃ k,fun hx => ?_⟩
    obtain ⟨i,hi⟩ := D k ((E.yes _ (h₁ k)).mp hx)
    exact ⟨_,nat_omega i,_,Syntax.entry E.w hf' i,(mem_graph _ _ _).mpr rfl,hi⟩

include m h p hd hc in
theorem total (ha : A ∈ S.ext d) (ht : A.IsTransitive) (hj : J ∈ S.ext d) (H : E.closed S A J)
    (u : Code) (hu : u.raw ∈ A) : ∃ v ∈ book V, pair u.raw v ∈ J := by
  induction u with
  | bit n =>
    have hb := registered h (a := .bit n) (h.num n)
    exact ⟨_,hb,H _ hu _ hb (.inl ⟨nat_omega n,rfl⟩)⟩
  | neg u ih =>
    have hu' := trans_right ht (show pair (nat 0) u.raw ∈ A from hu)
    obtain ⟨b,hb,hj'⟩ := ih hu'
    obtain ⟨b,rfl⟩ := genuine hb
    have hm := registered h (S.neg_mem (c := b) (h.transitive.mem_trans hb (book_mem h m)))
    exact ⟨_,hm,H _ hu _ hm (.inr ⟨neg_not_num u,neg_not_num b,.inl
      ⟨_,E.w.transitive.mem_trans hu' ha,_,hb,rfl,rfl,hj'⟩⟩)⟩
  | join f ih =>
    have hg : graph (fun i => (f i).raw) ∈ A := trans_right ht
      (show pair (nat 1) (graph (fun i => (f i).raw)) ∈ A from hu)
    exact E.join_step m h S p hd hc hj H hu (E.w.transitive.mem_trans hg ha)
      (fun i => ih i (trans_right ht (ht.mem_trans
        ((mem_graph (fun j => (f j).raw) i _).mpr rfl) hg)))

end Context

include m h S p hd hc in
theorem representative (w : Ground (S.ext d)) (u : Code) (hu : u.raw ∈ S.ext d) :
    ∃ b : Code, b.raw ∈ V ∧ ∀ x, evaluate c x = d → (x ∈ u.denote ↔ x ∈ b.denote) := by
  obtain ⟨E⟩ := context m h S p hd hc w
  obtain ⟨A,hA,ha,ht⟩ := transitiveCover w.auxForcing w.chk hu
  obtain ⟨J,hj,H,K⟩ := fixed w hA E.t E.p E.y
  obtain ⟨v,hv,Hv⟩ := E.total m h S p hd hc hA ht hj K u ha
  obtain ⟨b,rfl⟩ := genuine hv
  exact ⟨b,h.transitive.mem_trans hv (book_mem h m),fun _ hx => E.correct H hx Hv⟩

include m h S p hd hc in
theorem fibre (w : Ground (S.ext d)) (C : Cuts) (a : ℕ → Code)
    (u : Code) (hu : u.raw ∈ S.ext d) :
    ∃ b : Code, b.raw ∈ V ∧
      Conditional.kernel c C a d u.denote = Conditional.kernel c C a d b.denote ∧
      ∀ x, evaluate c x = d → (x ∈ u.denote ↔ x ∈ b.denote) := by
  obtain ⟨b,hb,H⟩ := representative m h S p hd hc w u hu
  exact ⟨b,hb,Conditional.fibre_mass c C a H,H⟩

end ProofTable
end IU1084.Laws
end

/- SectionHeights.lean -/
/-! A countable dictionary for the conditional probability calculation.
The join criterion compares excess over clopen sets. It does not require
pairwise disjoint children or continuity of the observed law. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open scoped Topology
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.InvariantChoice.FiniteSlices
open Conditional (pref)
namespace Heights

def box (n : ℕ) : Set Cantor :=
  {x | ∃ j, j < L n ∧ digit (Rn n) j ∧ x ∈ pref j}

theorem box_codes (h : Ground V) (S : RandomModel V) (p : Symmetry V) :
    Represents V (fun n x => x ∈ box n) := by
  have l : Rec L := ActualTotalRecursiveIn.left
  have r : Rec Rn := ActualTotalRecursiveIn.right
  simp only [box,Set.mem_ofPred_eq]
  apply Represents.ex h S p
  exact Represents.and h (Represents.lt h S p r (ActualTotalRecursiveIn.comp l l))
    (Represents.and h (Represents.dig h S p (ActualTotalRecursiveIn.comp r l) r)
      (Represents.sub h S p (Conditional.pref_codes h S p) r))

theorem box_empty : box 0 = ∅ := by ext; simp [box,L]

theorem clopen_box {U : Set Cantor} (hu : IsClopen U) : ∃ n, box n = U := by
  let A := {j | IsOpen (pref j) ∧ pref j ⊆ U}
  have h : U ⊆ ⋃ j ∈ A, pref j := by
    intro x hx
    obtain ⟨k,hk⟩ := PiNat.exists_disjoint_cylinder hu.isOpen.isClosed_compl
      (show x ∉ Uᶜ from not_not.mpr hx)
    obtain ⟨j,hj,hx'⟩ := Conditional.address k x
    have he := Conditional.cell_pref hx'
    rw [InvariantsUniversality.Chapter4.Eggleston.cantorPrefixObservations_cell,hj] at he
    apply Set.mem_iUnion.mpr
    refine ⟨j,Set.mem_iUnion.mpr ⟨?_,hx'⟩⟩
    change IsOpen (pref j) ∧ pref j ⊆ U
    rw [he]
    exact ⟨PiNat.isOpen_cylinder _ _ _,fun y hy =>
      by_contra fun hn => Set.disjoint_left.mp hk hn hy⟩
  obtain ⟨F,hF,hfin,H⟩ := hu.isClosed.isCompact.elim_finite_subcover_image
    (b := A) (fun _ hj => hj.1) h
  obtain ⟨k,hk⟩ := hfin.bddAbove
  obtain ⟨b,hb⟩ := LexCuts.addr (k+1) (fun j => decide (j ∈ F))
  refine ⟨Nat.pair (k+1) b,?_⟩
  simp only [box,L,Rn,Nat.unpair_pair]
  apply Set.Subset.antisymm
  · rintro x ⟨j,hj,hb',hx⟩
    exact (hF (of_decide_eq_true ((hb _ hj).mpr hb'))).2 hx
  · intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (H hx)
    obtain ⟨hfj,he⟩ := Set.mem_iUnion.mp hj
    have hj' := Nat.lt_succ_of_le (hk hfj)
    exact ⟨j,hj',(hb _ hj').mp (decide_eq_true hfj),he⟩

abbrev mass := fairHaar.real

theorem dense {U : Set Cantor} (hu : MeasurableSet U) {ε : ℝ} (he : 0 < ε) :
    ∃ i, mass (U \ box i) < ε ∧ mass (box i \ U) < ε := by
  let η : FiniteMeasure Cantor := ⟨fairHaar,inferInstance⟩
  let : (η : Measure Cantor).OuterRegular := inferInstanceAs fairHaar.OuterRegular
  let : (η : Measure Cantor).InnerRegularCompactLTTop :=
    inferInstanceAs fairHaar.InnerRegularCompactLTTop
  obtain ⟨D,hd,H⟩ := clopen_approx_measure η
    hu ε he
  obtain ⟨i,rfl⟩ := clopen_box hd
  have ht : mass (symmDiff U (box i)) < ε := ENNReal.toReal_lt_of_lt_ofReal H
  exact ⟨i,(measureReal_mono Set.subset_union_left).trans_lt ht,
    (measureReal_mono Set.subset_union_right).trans_lt ht⟩

theorem triangle (U V B : Set Cantor) : mass (U \ B) ≤ mass (U \ V) + mass (V \ B) := by
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  rintro x ⟨hx,hx'⟩
  by_cases h : x ∈ V
  · exact .inr ⟨h,hx'⟩
  · exact .inl ⟨hx,h⟩

variable {C : Cuts}

theorem between (C : Cuts) {a b : ℝ} (ha : 0 ≤ a) (h : a < b) (hb : b ≤ 1) :
    ∃ i, a < C.value i ∧ C.value i < b := by
  obtain ⟨x,hx,hx'⟩ := exists_between h
  obtain ⟨y,hy,hy'⟩ := exists_between hx'
  obtain ⟨i,h₁,h₂⟩ := C.dense x y (ha.trans_lt hx) hy (hy'.trans_le hb)
  exact ⟨i,hx.trans h₁,h₂.trans hy'⟩

def query (C : Cuts) (U : Set Cantor) (i j : ℕ) := mass (U \ box i) < C.value j

theorem neg_iff (C : Cuts) {U : Set Cantor} (hu : MeasurableSet U) (i j : ℕ) :
    query C Uᶜ i j ↔ mass (box i)ᶜ < C.value j ∨
      ∃ k, ¬query C U i k ∧ mass (box i)ᶜ < C.value j + C.value k := by
  have he : mass (box i)ᶜ = mass (Uᶜ \ box i) + mass (U \ box i) := by
    have ht := measureReal_sdiff_add_inter (μ := fairHaar) (s := (box i)ᶜ) hu
    rw [show (box i)ᶜ \ U = Uᶜ \ box i by ext; simp; tauto,
      show (box i)ᶜ ∩ U = U \ box i by ext; simp; tauto] at ht
    exact ht.symm
  have hp : 0 ≤ mass (U \ box i) := measureReal_nonneg
  unfold query
  rw [he]
  constructor
  · intro h
    by_cases hh : mass (Uᶜ \ box i) + mass (U \ box i) < C.value j
    · exact .inl hh
    obtain ⟨k,hk,hk'⟩ := between C (a := mass (Uᶜ \ box i) + mass (U \ box i) - C.value j)
      (b := mass (U \ box i)) (by linarith) (by linarith) measureReal_le_one
    exact .inr ⟨k,not_lt.mpr hk'.le,by linarith⟩
  · rintro (H|⟨k,hk,H⟩) <;> linarith

theorem exhaustion (A : ℕ → Set Cantor) (B : Set Cantor) {r : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ m, mass (box m \ B) < r ∧ ∀ n, mass (A n \ box m) < ε) :
    mass ((⋃ n, A n) \ B) ≤ r := by
  let F (k : ℕ) := (⋃ i ∈ Finset.range k, A i) \ B
  have mono : Monotone F := fun i j hij =>
    Set.sdiff_subset_sdiff (Set.biUnion_subset_biUnion_left (Finset.range_mono hij)) Set.Subset.rfl
  have eq : (⋃ k, F k) = (⋃ n, A n) \ B := by
    ext x
    simp only [F,Set.mem_iUnion,Set.mem_sdiff,Finset.mem_range]
    constructor
    · rintro ⟨_,⟨i,_,hi⟩,hx⟩
      exact ⟨⟨i,hi⟩,hx⟩
    · rintro ⟨⟨i,hi⟩,hx⟩
      exact ⟨i+1,⟨i,Nat.lt_succ_self i,hi⟩,hx⟩
  have ht := (ENNReal.tendsto_toReal (measure_ne_top fairHaar _)).comp
    (tendsto_measure_iUnion_atTop (μ := fairHaar) mono)
  rw [eq] at ht
  apply le_of_tendsto ht
  apply Eventually.of_forall
  intro k
  change mass (F k) ≤ r
  by_contra! hh
  obtain ⟨ε,hε,hk⟩ : ∃ ε : ℝ, 0 < ε ∧ (k:ℝ) * ε < mass (F k) - r := by
    refine ⟨(mass (F k)-r) / (k+1:ℝ),div_pos (by linarith) (by positivity),?_⟩
    have he : 0 < (k+1:ℝ) := by positivity
    rw [← mul_div_assoc,div_lt_iff₀ he]
    nlinarith
  obtain ⟨m,hm,ha⟩ := h ε hε
  have hbound : mass ((⋃ i ∈ Finset.range k, A i) \ box m) ≤ (k:ℝ) * ε := by
    have hu := measureReal_biUnion_finset_le (μ := fairHaar) (Finset.range k)
      (fun i => A i \ box m)
    refine le_trans ?_ (hu.trans ?_)
    · refine measureReal_mono ?_ (measure_ne_top _ _)
      rintro x ⟨hx,hx'⟩
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hj,he⟩ := Set.mem_iUnion.mp hi
      exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hj,he,hx'⟩⟩
    · simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (Finset.range k)
        (fun i => mass (A i \ box m)) ε (fun i _ => (ha i).le)
  have htri : mass (F k) ≤ _ := triangle (⋃ i ∈ Finset.range k, A i) (box m) B
  linarith

theorem union_iff (hi : ∀ i, 0 < C.value i ∧ C.value i < 1) (A : ℕ → Set Cantor)
    (hm : ∀ i, MeasurableSet (A i)) (i j : ℕ) :
    query C (⋃ n, A n) i j ↔ ∃ k, C.value k < C.value j ∧
      ∀ l, ∃ m, query C (box m) i k ∧ ∀ n, query C (A n) m l := by
  unfold query
  constructor
  · intro h
    obtain ⟨k,hk,hk'⟩ := between C measureReal_nonneg h (hi j).2.le
    refine ⟨k,hk',fun l => ?_⟩
    obtain ⟨m,h₁,h₂⟩ := dense (MeasurableSet.iUnion hm)
      (lt_min (hi l).1 (sub_pos.mpr hk))
    refine ⟨m,?_,fun n => ?_⟩
    · exact (triangle (box m) (⋃ n, A n) (box i)).trans_lt (by
        have := h₂.trans_le (min_le_right _ _)
        exact add_lt_of_lt_sub_right this)
    · exact (measureReal_mono (Set.sdiff_subset_sdiff (Set.subset_iUnion A n)
        Set.Subset.rfl)).trans_lt (h₁.trans_le (min_le_left _ _))
  · rintro ⟨k,hk,H⟩
    refine lt_of_le_of_lt (exhaustion _ _ ?_) hk
    intro ε hε
    obtain ⟨l,_,hl⟩ := between C (a := 0) (b := min ε 1) le_rfl
      (lt_min hε zero_lt_one) (min_le_right _ _)
    obtain ⟨m,hm,hn⟩ := H l
    exact ⟨m,hm,fun n => (hn n).trans (hl.trans_le (min_le_left _ _))⟩

end Heights
end IU1084.Laws
end

/- NumericTemplates.lean -/
/-! Code generation for the numerical constants in the three Borel operations. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open InvariantsUniversality.InvariantChoice.FiniteSlices
namespace Heights
variable {f g k : ℕ → ℕ}

theorem recL (hf : Rec f) : Rec (fun n => L (f n)) :=
  ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.left hf
theorem recR (hf : Rec f) : Rec (fun n => Rn (f n)) :=
  ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.right hf
theorem recPair (hf : Rec f) (hg : Rec g) : Rec (fun n => Nat.pair (f n) (g n)) :=
  ActualTotalRecursiveIn.pair hf hg
theorem recEven (hf : Rec f) : Rec (fun n => 2 * f n) :=
  ActualTotalRecursiveIn.comp (ActualTotalRecursiveIn.mulConst 2) hf
theorem recSuc (hf : Rec f) : Rec (fun n => f n + 1) :=
  ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.succ hf

macro "indices" : tactic =>
  `(tactic| (repeat' first
    | exact ActualTotalRecursiveIn.id
    | apply recL
    | apply recR
    | apply recPair
    | apply recEven
    | apply recSuc))

structure Bank (V : ZFSet.{0}) (C : Cuts) where
  h : Ground V
  S : RandomModel V
  p : Symmetry V
  m : MeasureTables
  I : C.Internal V
  hi : ∀ i, 0 < C.value i ∧ C.value i < 1
  b : ℕ → Code
  hb : Coded V b
  repr : ∀ i, (b i).denote = box i

namespace Bank
variable {C : Cuts} (E : Bank V C)

include E in
theorem tests (hf : Rec f) : Coded V (fun i => C.B (f i)) :=
  Compare.reindex E.h E.S E.p E.I.tests (E.p.recursive f hf)

include E in
theorem boxes (hf : Rec f) : Coded V (fun i => E.b (f i)) :=
  Compare.reindex E.h E.S E.p E.hb (E.p.recursive f hf)

include E in
theorem smaller {a : ℕ → Code} (ha : Coded V a) (hg : Rec g) :
    Represents V (fun n _ => mass (a n).denote < C.value (g n)) :=
  Represents.diagonal E.h E.S (Compare.less E.h E.m E.S E.p ha (E.tests hg))

include E in
theorem less (hf : Rec f) (hg : Rec g) :
    Represents V (fun n _ => C.value (f n) < C.value (g n)) :=
  E.smaller (E.tests hf) hg

include E in
theorem excess {a : ℕ → Code} (ha : Coded V a) (hf : Rec f) (hg : Rec g) :
    Represents V (fun n _ => query C (a n).denote (f n) (g n)) := by
  apply (E.smaller (Syntax.meets E.h ha (Syntax.negs E.h (E.boxes hf))) hg).congr
  intro n _
  rw [Code.denote_meet,Code.denote,E.repr]
  rfl

include E in
theorem excess_box (hk : Rec k) (hf : Rec f) (hg : Rec g) :
    Represents V (fun n _ => query C (box (k n)) (f n) (g n)) := by
  simpa only [E.repr] using E.excess (E.boxes hk) hf hg

include E in
theorem excess_bit (hk : Rec k) (hf : Rec f) (hg : Rec g) :
    Represents V (fun n _ => query C (Code.bit (k n)).denote (f n) (g n)) :=
  E.excess (a := fun n => Code.bit (k n)) (E.p.recursive _ hk) hf hg

include E in
theorem lack (hf : Rec f) (hg : Rec g) :
    Represents V (fun n _ => mass (box (f n))ᶜ < C.value (g n)) := by
  simpa only [Code.denote,E.repr] using E.smaller (Syntax.negs E.h (E.boxes hf)) hg

include E in
theorem gap (hf : Rec f) (hg : Rec g) (hk : Rec k) :
    Represents V (fun n _ => mass (box (f n))ᶜ < C.value (g n) + C.value (k n)) := by
  have he : Code.empty.raw ∈ V := E.S.meet_mem (a := Code.bit 0) (E.h.num 0)
    (E.S.neg_mem (c := Code.bit 0) (E.h.num 0))
  have left := Compare.mix_coded E.h E.S E.p (Syntax.negs E.h (E.boxes hf))
    (Syntax.constant E.h (E.S.neg_mem he))
  have right := Compare.mix_coded E.h E.S E.p (E.tests hg) (Syntax.negs E.h (E.tests hk))
  apply (Represents.diagonal E.h E.S (Compare.less E.h E.m E.S E.p left right)).congr
  intro n _
  rw [Compare.mix_mass,Compare.mix_mass,Code.denote,Code.denote,Code.denote,
    E.repr,Code.denote_empty,Set.compl_empty,measureReal_compl (C.B (k n)).measurable,
    show fairHaar.real Set.univ = 1 by simp [Measure.real]]
  unfold Cuts.value mass
  constructor <;> intro hh <;> linarith

include E in
theorem all (U : ℕ → ℕ → Cantor → Prop)
    (hu : Represents V (fun n x => U (L n) (Rn n) x)) :
    Represents V (fun n x => ∀ j, U n j x) := by
  apply (Represents.neg E.h (Represents.ex E.h E.S E.p (fun n j x => ¬ U n j x)
    (Represents.neg E.h hu))).congr
  intro n x
  simp

end Bank
end Heights
end IU1084.Laws
end

/- SectionTemplates.lean -/
/-! Fixed programs on a single comparison tape. The complement and union
programs take their children's answers as input bits, so the same programs
work at every rank and at every external parameter. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

namespace Heights
open InvariantsUniversality.InvariantChoice.FiniteSlices

def slice (b : Code) (y : Cantor) := {z | weave y z ∈ b.denote}

theorem slice_ms (b : Code) (y) : MeasurableSet (slice b y) :=
  (continuous_weave y).measurable b.measurable

def complement (C : Cuts) (n : ℕ) (x : Cantor) :=
  mass (box (L n))ᶜ < C.value (Rn n) ∨
    ∃ k, x (Nat.pair (L n) k) ≠ true ∧ mass (box (L n))ᶜ < C.value (Rn n) + C.value k

def supremum (C : Cuts) (n : ℕ) (x : Cantor) :=
  ∃ k, C.value k < C.value (Rn n) ∧ ∀ l, ∃ m, query C (box m) (L n) k ∧
    ∀ r, x (Nat.pair r (Nat.pair m l)) = true

def initial (C : Cuts) (n : ℕ) (y : Cantor) :=
  ∃ i, (L n = 2*i ∧ (y i ≠ true ∨ mass (box (L (Rn n)))ᶜ < C.value (Rn (Rn n)))) ∨
    (L n = 2*i+1 ∧ query C (Code.bit i).denote (L (Rn n)) (Rn (Rn n)))

variable {C : Cuts}

theorem initial_iff (hi : ∀ i, 0 < C.value i ∧ C.value i < 1) (y : Cantor)
    (n i j : ℕ) : initial C (Nat.pair n (Nat.pair i j)) y ↔ query C (slice (.bit n) y) i j := by
  have he (k) : query C (slice (.bit (2*k)) y) i j ↔
      y k ≠ true ∨ mass (box i)ᶜ < C.value j := by
    by_cases hy : y k = true
    · have hs : slice (.bit (2*k)) y = Set.univ := by ext; simp [slice,Code.denote,weave_even,hy]
      simp [query,hs,hy,Set.compl_eq_univ_sdiff]
    · have hs : slice (.bit (2*k)) y = ∅ := by ext; simp [slice,Code.denote,weave_even,hy]
      simp [query,hs,hy,mass,(hi j).1]
  have ho (k) : slice (.bit (2*k+1)) y = (Code.bit k).denote := by
    ext; simp [slice,Code.denote,weave_odd]
  simp only [initial,L,Rn,Nat.unpair_pair]
  constructor
  · rintro ⟨k,⟨rfl,h⟩|⟨rfl,h⟩⟩
    · exact (he k).mpr h
    · rwa [ho]
  · intro h
    rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with hh|hh
    · exact ⟨_,.inl ⟨hh,(he _).mp (hh ▸ h)⟩⟩
    · exact ⟨_,.inr ⟨hh,by rw [← ho,← hh]; exact h⟩⟩

namespace Bank
variable (E : Bank V C)
include E

theorem neg_program : Represents V (complement C) := by
  unfold complement
  apply Represents.or E.h
  · apply E.lack <;> indices
  apply Represents.ex E.h E.S E.p
  apply Represents.and E.h
  · apply Represents.neg E.h
    apply Represents.bit E.p
    indices
  · apply E.gap <;> indices

theorem join_program : Represents V (supremum C) := by
  unfold supremum
  apply Represents.ex E.h E.S E.p
  apply Represents.and E.h
  · apply E.less <;> indices
  apply E.all
  apply Represents.ex E.h E.S E.p
  apply Represents.and E.h
  · apply E.excess_box <;> indices
  apply E.all
  have l : Rec L := ActualTotalRecursiveIn.left
  have r : Rec Rn := ActualTotalRecursiveIn.right
  exact Represents.bit E.p (recPair r (recPair (recR l) (recR (recL l))))

theorem bit_program : Represents V (initial C) := by
  unfold initial
  apply Represents.ex E.h E.S E.p
  apply Represents.or E.h
  · apply Represents.and E.h
    · apply Represents.eq E.h E.S E.p <;> indices
    apply Represents.or E.h
    · apply Represents.neg E.h
      apply Represents.bit E.p
      indices
    · apply E.lack <;> indices
  · apply Represents.and E.h
    · apply Represents.eq E.h E.S E.p <;> indices
    · apply E.excess_bit <;> indices

end Bank

structure Programs (V : ZFSet.{0}) (C : Cuts) where
  bit : ℕ → Code
  neg : ℕ → Code
  join : ℕ → Code
  hb : Coded V bit
  hn : Coded V neg
  hj : Coded V join
  bit_eval : ∀ n x, x ∈ (bit n).denote ↔ initial C n x
  neg_eval : ∀ n x, x ∈ (neg n).denote ↔ complement C n x
  join_eval : ∀ n x, x ∈ (join n).denote ↔ supremum C n x

theorem programs (E : Bank V C) : Nonempty (Programs V C) := by
  obtain ⟨b,hb,Hb⟩ := E.bit_program
  obtain ⟨a,ha,Ha⟩ := E.neg_program
  obtain ⟨g,hg,Hg⟩ := E.join_program
  exact ⟨⟨b,a,g,hb,ha,hg,Hb,Ha,Hg⟩⟩

def computes (C : Cuts) (b : Code) (f : ℕ → Code) :=
  ∀ y i j, y ∈ (f (Nat.pair i j)).denote ↔ query C (slice b y) i j

namespace Programs
variable (D : Programs V C)

theorem atom (hi : ∀ i, 0 < C.value i ∧ C.value i < 1) (n : ℕ) :
    computes C (.bit n) (fun i => D.bit (Nat.pair n i)) :=
  fun y i j => (D.bit_eval _ y).trans (initial_iff hi y n i j)

theorem child {b : Code} {f : ℕ → Code} (H : computes C b f) :
    computes C b.neg (fun n => (D.neg n).pullBit f) := by
  intro y i j
  have he := Code.denote_pullBit (s := f) (f := evaluate f) (by simp [evaluate]) (D.neg (Nat.pair i j))
  rw [he,Set.mem_preimage,D.neg_eval,show slice b.neg y = (slice b y)ᶜ from rfl,
    neg_iff C (slice_ms b y)]
  have e (k) := H y i k
  simp only [complement,L,Rn,Nat.unpair_pair,evaluate,ne_eq,decide_eq_true_eq,e]

theorem children (hi : ∀ i, 0 < C.value i ∧ C.value i < 1) {b : ℕ → Code} {f : ℕ → Code}
    (H : ∀ n, computes C (b n) (fun i => f (Nat.pair n i))) :
    computes C (.join b) (fun i => (D.join i).pullBit f) := by
  intro y i j
  have he := Code.denote_pullBit (s := f) (f := evaluate f) (by simp [evaluate]) (D.join (Nat.pair i j))
  have eq : slice (.join b) y = ⋃ n, slice (b n) y := by ext; simp [slice,Code.denote]
  have e (n m l) := H n y m l
  rw [he,Set.mem_preimage,D.join_eval,eq,union_iff hi _ (fun n => slice_ms _ _)]
  simp only [supremum,L,Rn,Nat.unpair_pair,evaluate,decide_eq_true_eq,e]

end Programs
end Heights
end IU1084.Laws
end

/- RawSubstitution.lean -/
/-! A first-order test of graph substitution for the fixed comparison
programs. Only entries with genuine input and output syntax are queried. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open IU16410
namespace Heights
open Cover ProofTable

abbrev rows (a : ℕ → Code) := graph fun i => (a i).raw

def obeys (V T O Z I s F : ZFSet.{0}) :=
  ∀ u ∈ T, ∀ v ∈ T, pair u v ∈ F →
    (u ∈ O ∧ pair u v ∈ s) ∨ (u ∉ O ∧ v ∉ O ∧
    ((∃ a ∈ T, ∃ b ∈ T, u = pair Z a ∧ v = pair Z b ∧ pair a b ∈ F) ∨
      ∃ g ∈ V, ∃ f ∈ V, u = pair I g ∧ v = pair I f ∧
        ∀ i ∈ O, ∃ a ∈ T, ∃ b ∈ T, pair i a ∈ g ∧ pair i b ∈ f ∧ pair a b ∈ F))

def substGraph (V T O Z I s g f : ZFSet.{0}) :=
  ∃ F ∈ V, pair (pair I g) (pair I f) ∈ F ∧ obeys V T O Z I s F

variable (m : MeasureTables) (h : Ground V) (S : RandomModel V) (p : PullbackClosure V)
  {s g f : ℕ → Code}

include h m in
theorem row_mem {u : ℕ → Code} (hu : (Code.join u).raw ∈ book V) : Coded V u :=
  h.right (x := nat 1) (h.transitive.mem_trans hu (book_mem h m))

theorem obeys_exact {F} (H : obeys V (book V) ZFSet.omega (nat 0) (nat 1) (rows s) F)
    {a b : Code} (ha : a.raw ∈ book V) (hb : b.raw ∈ book V) (he : pair a.raw b.raw ∈ F) :
    b = a.pullBit s := by
  induction a generalizing b with
  | bit n =>
    rcases H _ ha _ hb he with ⟨_,e⟩|⟨h',_⟩
    · exact Code.raw_injective ((mem_graph _ _ _).mp e).symm
    · exact (h' (nat_omega n)).elim
  | neg a ih =>
    rcases H _ ha _ hb he with ⟨h',_⟩|⟨_,_,⟨x,hx,y,hy,e,hb',hf⟩|⟨u,_,v,_,e,_⟩⟩
    · exact (neg_not_num _ h').elim
    · obtain rfl := (pair_inj.mp e).2
      obtain ⟨z,rfl⟩ := genuine hy
      have e' : b = z.neg := Code.raw_injective hb'
      rw [e',ih hx hy hf,Code.pullBit]
    · exact (Nat.zero_ne_one (nat_injective (pair_inj.mp e).1)).elim
  | join a ih =>
    rcases H _ ha _ hb he with ⟨h',_⟩|⟨_,hn,⟨x,_,y,_,e,_⟩|⟨u,_,v,_,e,hb',hf⟩⟩
    · exact (join_not_num _ h').elim
    · exact (Nat.one_ne_zero (nat_injective (pair_inj.mp e).1)).elim
    · obtain rfl := (pair_inj.mp e).2
      obtain ⟨b,rfl,rfl⟩ := join_shape hn hb'
      apply congrArg Code.join
      funext i
      obtain ⟨x,hx,y,hy,he',he'',H'⟩ := hf _ (nat_omega i)
      obtain rfl := (mem_graph _ _ _).mp he'
      obtain rfl := (mem_graph _ _ _).mp he''
      exact ih i hx hy H'

include h m S p in
theorem substitution (hs : Coded V s) (hg : Coded V g) (hf : Coded V f) :
    substGraph V (book V) ZFSet.omega (nat 0) (nat 1) (rows s) (rows g) (rows f) ↔
      f = fun i => (g i).pullBit s := by
  constructor
  · rintro ⟨F,_,he,H⟩
    have eq := obeys_exact H (registered h (Syntax.joins h hg))
      (registered h (Syntax.joins h hf)) he
    exact Code.join.inj eq
  · rintro rfl
    obtain ⟨F,hF,H⟩ := p.syntaxGraph _ hs _ (book_mem h m) (fun _ hx => genuine hx)
    have edge (a : Code) (ha : a.raw ∈ book V) : pair a.raw (a.pullBit s).raw ∈ F := by
      obtain ⟨u,hu⟩ := H.total _ ha
      rwa [← H.exact _ _ hu]
    refine ⟨F,hF,edge _ (registered h (Syntax.joins h hg)),?_⟩
    intro u hu v hv he
    obtain ⟨a,rfl⟩ := genuine hu
    obtain rfl := H.exact a v he
    cases a with
    | bit n => exact .inl ⟨nat_omega _,(mem_graph _ _ _).mpr rfl⟩
    | neg a =>
      have ha := registered h (a := a) (h.right (x := nat 0)
        (h.transitive.mem_trans hu (book_mem h m)))
      have hb := registered h (a := a.pullBit s) (h.right (x := nat 0)
        (h.transitive.mem_trans hv (book_mem h m)))
      exact .inr ⟨neg_not_num _,neg_not_num _,.inl ⟨_,ha,_,hb,rfl,rfl,edge _ ha⟩⟩
    | join a =>
      have ha := row_mem m h hu
      have hb : Coded V (fun i => (a i).pullBit s) := Syntax.compose h S p hs ha
      refine .inr ⟨join_not_num _,join_not_num _,.inr ⟨_,ha,_,hb,rfl,rfl,?_⟩⟩
      intro n hn
      obtain ⟨i,rfl⟩ := (omega_iff _).mp hn
      have hm := registered h (Syntax.entry h ha i)
      exact ⟨_,hm,_,registered h (Syntax.entry h hb i),(mem_graph _ _ _).mpr rfl,
        (mem_graph _ _ _).mpr rfl,edge _ hm⟩

end Heights
end IU1084.Laws
end

/- TapeRows.lean -/
/-! Flattening and extracting a row use the same ordered pairing as the
public recursive projections. Only graphs in V are admitted as tapes. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open IU16410
open InvariantsUniversality.InvariantChoice.FiniteSlices
namespace Heights
open Cover ProofTable

def tapes (V : ZFSet.{0}) := (sUnion (sUnion (book V))).sep fun r =>
  pair (nat 1) r ∈ book V ∧ pair (nat 1) r ∉ ZFSet.omega

def extract (V O G H i r z : ZFSet.{0}) := ∀ n ∈ O, ∀ j ∈ O,
  pair n i ∈ G → pair n j ∈ H → ∀ t ∈ V, pair j t ∈ r ↔ pair n t ∈ z

theorem tape_mem (m : MeasureTables) (h : Ground V) : tapes V ∈ V := by
  apply h.cut (h.union (h.union (book_mem h m))) (Q := fun s =>
    pair (s 1).val (s 0).val ∈ (s 2).val ∧ pair (s 1).val (s 0).val ∉ (s 3).val)
    (push ⟨_,h.num 1⟩ (push ⟨_,book_mem h m⟩ (fun _ => ⟨_,h.infinity⟩)))
  · first_order h
  · exact fun _ => Iff.rfl

theorem tape (h : Ground V) {f} (hf : Coded V f) : rows f ∈ tapes V := by
  have ht := registered h (Syntax.joins h hf)
  exact mem_sep.mpr ⟨right_mem ht,ht,join_not_num f⟩

theorem as_rows (m : MeasureTables) (h : Ground V) {r} (hr : r ∈ tapes V) :
    ∃ f, Coded V f ∧ r = rows f := by
  obtain ⟨_,ht,hn⟩ := mem_sep.mp hr
  obtain ⟨a,he⟩ := genuine ht
  obtain ⟨f,_,rfl⟩ := join_shape (b := a) (by rwa [he]) he
  exact ⟨f,h.transitive.mem_trans hr (tape_mem m h),rfl⟩

theorem extract_iff (h : Ground V) (i : ℕ) {f g} (hf : Coded V f) :
    extract V ZFSet.omega Canonical.left Canonical.right (nat i) (rows f) (rows g) ↔
      f = fun j => g (Nat.pair i j) := by
  constructor
  · intro H
    funext j
    obtain ⟨hn,h₁,h₂⟩ := (unpair_iff i j _).mpr rfl
    have he := (H _ hn _ (nat_omega j) h₁ h₂ _ (Syntax.entry h hf j)).mp
      ((mem_graph _ _ _).mpr rfl)
    exact Code.raw_injective ((mem_graph _ _ _).mp he).symm
  · rintro rfl n hn j hj h₁ h₂ t _
    obtain ⟨k,rfl⟩ := (omega_iff _).mp hj
    obtain rfl := (unpair_iff i k _).mp ⟨hn,h₁,h₂⟩
    rw [rows,rows,mem_graph,mem_graph]

theorem flatten (h : Ground V) (p : Symmetry V) {f : ℕ → ℕ → Code}
    (hf : graph (fun i => rows (f i)) ∈ V) : Coded V (fun n => f (L n) (Rn n)) := by
  let F := graph (fun i => rows (f i))
  have hl : Canonical.left ∈ V := p.recursive _ ActualTotalRecursiveIn.left
  have hr : Canonical.right ∈ V := p.recursive _ ActualTotalRecursiveIn.right
  have hm (i) : rows (f i) ∈ V := h.right (h.transitive.mem_trans
    ((mem_graph (fun i => rows (f i)) i _).mpr rfl) hf)
  have hh (i j) := Syntax.entry h (f := f i) (hm i) j
  let Q (G H B n e : ZFSet.{0}) := ∃ i ∈ V, ∃ j ∈ V, ∃ z ∈ V, ∃ t ∈ V,
    pair n i ∈ G ∧ pair n j ∈ H ∧ pair i z ∈ B ∧ pair j t ∈ z ∧ e = pair n t
  apply h.formGraph _ (P := Q Canonical.left Canonical.right F)
  · apply h.replacement (Q := fun s =>
      Q (s 2).val (s 3).val (s 4).val (s 1).val (s 0).val)
      (push ⟨_,hl⟩ (push ⟨_,hr⟩ (fun _ => ⟨F,hf⟩)))
    · unfold Q
      first_order h
    · exact fun _ _ => Iff.rfl
  · exact fun _ => hh _ _
  · intro n e _
    constructor
    · rintro ⟨i,_,j,_,z,_,t,_,h₁,h₂,h₃,h₄,rfl⟩
      obtain rfl := (mem_graph _ _ _).mp h₁
      obtain rfl := (mem_graph _ _ _).mp h₂
      obtain rfl := (mem_graph _ _ _).mp h₃
      obtain rfl := (mem_graph _ _ _).mp h₄
      rfl
    · rintro rfl
      exact ⟨_,h.num (L n),_,h.num (Rn n),_,hm (L n),_,hh (L n) (Rn n),
        (mem_graph _ _ _).mpr rfl,(mem_graph _ _ _).mpr rfl,(mem_graph _ _ _).mpr rfl,
        (mem_graph _ _ _).mpr rfl,rfl⟩

end Heights
end IU1084.Laws
end

/- SectionRules.lean -/
/-! The table of comparison programs is built entirely by Separation and
elementary adjunction in the transitive model. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open IU16410
open InvariantsUniversality.InvariantChoice.FiniteSlices
namespace Heights
open Cover

def step (V T U O Z I G H B N K F a r : ZFSet.{0}) :=
  (a ∈ O ∧ extract V O G H a r B) ∨ a ∉ O ∧
  ∃ s ∈ U, ∃ g ∈ V, substGraph V T O Z I s g r ∧
    ((g = N ∧ ∃ x ∈ T, a = pair Z x ∧ pair x s ∈ F) ∨
      (g = K ∧ ∃ b ∈ V, a = pair I b ∧ ∀ i ∈ O, ∃ x ∈ T, ∃ t ∈ U,
        pair i x ∈ b ∧ pair x t ∈ F ∧ extract V O G H i t s))

def post (V T U O Z I G H B N K F : ZFSet.{0}) :=
  ∀ e ∈ F, ∃ a ∈ T, ∃ r ∈ U, e = pair a r ∧ step V T U O Z I G H B N K F a r

def admits (V T U O Z I G H B N K e : ZFSet.{0}) :=
  ∃ F ∈ V, e ∈ F ∧ post V T U O Z I G H B N K F

theorem mono {T U O Z I G H B N K F J a r : ZFSet.{0}}
    (sub : F ⊆ J) (h : step V T U O Z I G H B N K F a r) :
    step V T U O Z I G H B N K J a r := by
  rcases h with h|⟨hn,s,hs,g,hg,hr,e⟩
  · exact .inl h
  refine .inr ⟨hn,s,hs,g,hg,hr,?_⟩
  rcases e with ⟨h₁,x,hx,h₂,he⟩|⟨h₁,b,hb,h₂,H'⟩
  · exact .inl ⟨h₁,x,hx,h₂,sub he⟩
  refine .inr ⟨h₁,b,hb,h₂,fun i hi => ?_⟩
  obtain ⟨x,hx,t,ht,h₃,h₄,h₅⟩ := H' i hi
  exact ⟨x,hx,t,ht,h₃,sub h₄,h₅⟩

namespace Programs
variable {C : Cuts} (D : Programs V C)

abbrev action := step V (book V) (tapes V) ZFSet.omega (nat 0) (nat 1)
  Canonical.left Canonical.right (rows D.bit) (rows D.neg) (rows D.join)

abbrev valid := post V (book V) (tapes V) ZFSet.omega (nat 0) (nat 1)
  Canonical.left Canonical.right (rows D.bit) (rows D.neg) (rows D.join)

def closed (J : ZFSet.{0}) :=
  ∀ a ∈ book V, ∀ r ∈ tapes V, D.action J a r → pair a r ∈ J

set_option maxHeartbeats 6000000 in
theorem table (E : Bank V C) : ∃ J ∈ V, D.valid J ∧ D.closed J := by
  let h := E.h
  have ht := book_mem h E.m
  have hu := tape_mem E.m h
  have hl : Canonical.left ∈ V := E.p.recursive _ ActualTotalRecursiveIn.left
  have hr : Canonical.right ∈ V := E.p.recursive _ ActualTotalRecursiveIn.right
  let J := (prod (book V) (tapes V)).sep (admits V (book V) (tapes V)
    ZFSet.omega (nat 0) (nat 1) Canonical.left Canonical.right (rows D.bit)
    (rows D.neg) (rows D.join))
  have hj : J ∈ V := by
    apply h.cut (h.chk.toGroundBase.prod ht hu) (Q := fun s => admits V
      (s 1).val (s 2).val (s 3).val (s 4).val (s 5).val (s 6).val (s 7).val
      (s 8).val (s 9).val (s 10).val (s 0).val)
      (push ⟨_,ht⟩ (push ⟨_,hu⟩ (push ⟨_,h.infinity⟩ (push ⟨_,h.num 0⟩ (push ⟨_,h.num 1⟩
        (push ⟨_,hl⟩ (push ⟨_,hr⟩ (push ⟨_,D.hb⟩ (push ⟨_,D.hn⟩ (fun _ => ⟨_,D.hj⟩))))))))))
    · unfold admits post step substGraph obeys extract
      first_order h
    · exact fun _ => Iff.rfl
  have hv : D.valid J := by
    intro e he
    obtain ⟨_,F,hF,hf,H⟩ := mem_sep.mp he
    obtain ⟨a,ha,r,hr',rfl,H'⟩ := H _ hf
    refine ⟨a,ha,r,hr',rfl,mono (F := F) ?_ H'⟩
    intro z hz
    obtain ⟨u,hU,t,hT,rfl,_⟩ := H _ hz
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hU,hT⟩,F,hF,hz,H⟩
  refine ⟨J,hj,hv,fun a ha r hR hs => ?_⟩
  have hm := h.chk.toGroundBase.pair (h.transitive.mem_trans ha ht) (h.transitive.mem_trans hR hu)
  have sub : J ⊆ insert (pair a r) J := fun _ => mem_insert_of_mem _
  refine mem_sep.mpr ⟨pair_mem_prod.mpr ⟨ha,hR⟩,_,h.insertMem hm hj,mem_insert _ _,?_⟩
  intro e he
  rcases mem_insert_iff.mp he with rfl|he
  · exact ⟨a,ha,r,hR,rfl,mono sub hs⟩
  obtain ⟨x,hx,t,ht',rfl,H⟩ := hv _ he
  exact ⟨x,hx,t,ht',rfl,mono sub H⟩

end Programs
end Heights
end IU1084.Laws
end

/- SectionSound.lean -/
/-! The membership table is total on the actual ground syntax. Even for
countable joins the entire array of child programs is chosen inside V. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open InvariantsUniversality.InvariantChoice.FiniteSlices
namespace Heights
open Cover ProofTable
namespace Programs
variable {C : Cuts} (D : Programs V C) (E : Bank V C) {J : ZFSet.{0}}
include E

theorem correct (H : D.valid J) {a : Code} {f} (hf : Coded V f)
    (hp : pair a.raw (rows f) ∈ J) : computes C a f := by
  induction a generalizing f with
  | bit i =>
    obtain ⟨u,_,r,_,eq,hr⟩ := H _ hp
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    rcases hr with ⟨_,he⟩|⟨ha,_⟩
    · rw [(extract_iff E.h i (g := D.bit) hf).mp he]
      exact D.atom E.hi i
    · exact (ha (nat_omega i)).elim
  | neg a ih =>
    obtain ⟨u,_,r,_,eq,hr⟩ := H _ hp
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    rcases hr with ⟨ha,_⟩|⟨_,s,hs,g,_,sub,branch⟩
    · exact (neg_not_num a ha).elim
    obtain ⟨t,ht,rfl⟩ := as_rows E.m E.h hs
    rcases branch with ⟨rfl,x,_,he,hx⟩|⟨_,_,_,he,_⟩
    · obtain rfl := (pair_inj.mp he).2
      rw [(substitution E.m E.h E.S E.p.toPullbackClosure ht D.hn hf).mp sub]
      exact D.child (ih ht hx)
    · exact (Nat.zero_ne_one (nat_injective (pair_inj.mp he).1)).elim
  | join a ih =>
    obtain ⟨u,_,r,_,eq,hr⟩ := H _ hp
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    rcases hr with ⟨ha,_⟩|⟨_,s,hs,g,_,sub,branch⟩
    · exact (join_not_num a ha).elim
    obtain ⟨t,ht,rfl⟩ := as_rows E.m E.h hs
    rcases branch with ⟨_,_,_,he,_⟩|⟨rfl,b,_,he,H'⟩
    · exact (Nat.one_ne_zero (nat_injective (pair_inj.mp he).1)).elim
    obtain rfl := (pair_inj.mp he).2
    rw [(substitution E.m E.h E.S E.p.toPullbackClosure ht D.hj hf).mp sub]
    apply D.children E.hi
    intro i
    obtain ⟨x,_,t',ht',hp',hx,hex⟩ := H' _ (nat_omega i)
    obtain rfl := (mem_graph _ _ _).mp hp'
    obtain ⟨r,hr,rfl⟩ := as_rows E.m E.h ht'
    rw [← (extract_iff E.h i (g := t) hr).mp hex]
    exact ih i hr hx

theorem total (hj : J ∈ V) (H : D.closed J) (a : Code) (ha : a.raw ∈ V) :
    ∃ r ∈ tapes V, pair a.raw r ∈ J := by
  induction a with
  | bit n =>
    have hf := Compare.reindex E.h E.S E.p D.hb (r := fun i => Nat.pair n i)
      (E.p.recursive _ (ActualTotalRecursiveIn.pair (ActualTotalRecursiveIn.const n)
        ActualTotalRecursiveIn.id))
    exact ⟨_,tape E.h hf,H _ (registered E.h ha) _ (tape E.h hf)
      (.inl ⟨nat_omega n,(extract_iff E.h n (g := D.bit) hf).mpr rfl⟩)⟩
  | neg a ih =>
    have ha' : a.raw ∈ V := E.h.right (x := nat 0) ha
    obtain ⟨r,hr,hx⟩ := ih ha'
    obtain ⟨s,hs,rfl⟩ := as_rows E.m E.h hr
    have hf := Syntax.compose E.h E.S E.p.toPullbackClosure hs D.hn
    exact ⟨_,tape E.h hf,H _ (registered E.h ha) _ (tape E.h hf)
      (.inr ⟨neg_not_num _,_,hr,_,D.hn,(substitution E.m E.h E.S E.p.toPullbackClosure
        hs D.hn hf).mpr rfl,.inl ⟨rfl,_,registered E.h ha',rfl,hx⟩⟩)⟩
  | join b ih =>
    have hb : Coded V b := E.h.right (x := nat 1) ha
    obtain ⟨f,hf,K⟩ := Cover.select E.h (tape_mem E.m E.h) hj hb
      (fun i => ih i (Syntax.entry E.h hb i))
    choose u hu he using fun i => as_rows E.m E.h (K i).1
    have eq : f = fun i => rows (u i) := funext he
    rw [eq] at hf K
    let t := fun n => u (L n) (Rn n)
    have ht : Coded V t := flatten E.h E.p hf
    have hf' := Syntax.compose E.h E.S E.p.toPullbackClosure ht D.hj
    refine ⟨_,tape E.h hf',H _ (registered E.h ha) _ (tape E.h hf')
      (.inr ⟨join_not_num _,_,tape E.h ht,_,D.hj,(substitution E.m E.h E.S E.p.toPullbackClosure
        ht D.hj hf').mpr rfl,.inr ⟨rfl,_,hb,rfl,?_⟩⟩)⟩
    intro i hi
    obtain ⟨n,rfl⟩ := (omega_iff _).mp hi
    exact ⟨_,registered E.h (Syntax.entry E.h hb n),_,(K n).1,(mem_graph _ _ _).mpr rfl,
      (K n).2,(extract_iff E.h n (g := t) (hu n)).mpr (by funext j; simp [t,L,Rn])⟩

end Programs
end Heights
end IU1084.Laws
end

/- GroundHeights.lean -/
/-! Ground code for vanishing conditional sampling mass. The parameter can
be arbitrary, including exceptional values for the observation law. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace Heights
variable {C : Cuts}

theorem comparison_codes (m : MeasureTables) (h : Ground V) (S : RandomModel V)
    (p : Symmetry V) (I : C.Internal V) (hi : ∀ i, 0 < C.value i ∧ C.value i < 1)
    {a : Code} (ha : a.raw ∈ V) :
    ∃ f, Coded V f ∧ computes C a f := by
  obtain ⟨b,hb,Hb⟩ := box_codes h S p
  let E : Bank V C := ⟨h,S,p,m,I,hi,b,hb,fun i => Set.ext (Hb i)⟩
  obtain ⟨D⟩ := programs E
  obtain ⟨J,hj,H,K⟩ := D.table E
  obtain ⟨r,hr,hp⟩ := D.total E hj K a ha
  obtain ⟨f,hf,rfl⟩ := as_rows m h hr
  exact ⟨f,hf,D.correct E H hf hp⟩

theorem zero_iff (hi : ∀ i, 0 < C.value i ∧ C.value i < 1) (U : Set Cantor) :
    (∀ j, query C U 0 j) ↔ fairHaar U = 0 := by
  simp only [query,box_empty,Set.sdiff_empty]
  constructor
  · intro H
    by_contra hn
    have hp : 0 < mass U := ENNReal.toReal_pos hn (measure_ne_top _ _)
    obtain ⟨j,_,hj⟩ := between C le_rfl hp measureReal_le_one
    exact absurd (H j) (not_lt.mpr hj.le)
  · intro hk j
    simpa [mass,Measure.real,hk] using (hi j).1

theorem zero_code (m : MeasureTables) (h : Ground V) (S : RandomModel V)
    (p : Symmetry V) (I : C.Internal V) (hi : ∀ i, 0 < C.value i ∧ C.value i < 1)
    {a : Code} (ha : a.raw ∈ V) :
    ∃ b : Code, b.raw ∈ V ∧ ∀ y, y ∈ b.denote ↔ fairHaar (slice a y) = 0 := by
  obtain ⟨f,hf,H⟩ := comparison_codes m h S p I hi ha
  have hg := Compare.reindex h S p hf (r := fun i => Nat.pair 0 i)
    (p.recursive _ (ActualTotalRecursiveIn.pair (ActualTotalRecursiveIn.const 0)
      ActualTotalRecursiveIn.id))
  refine ⟨_,S.neg_mem (Syntax.joins h (Syntax.negs h hg)),fun y => ?_⟩
  rw [← zero_iff hi]
  simp only [Code.denote,Set.mem_compl_iff,Set.mem_iUnion,not_exists,not_not]
  exact forall_congr' (H y 0)

end Heights
end IU1084.Laws
end

/- JointDraw.lean -/
/-! A single ground sampler for both coordinates, and the ground-coded
vanishing test for its restriction to the exact observation fibre. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open InvariantsUniversality.InvariantChoice.FiniteSlices
namespace Conditional
variable (h : Ground V) (S : RandomModel V) (p : Symmetry V)
  {C : Cuts} {a c : ℕ → Code}

theorem read_even (y z) : evaluate even (weave y z) = y := by
  funext n
  simp [evaluate,even,Code.denote,weave_even]

theorem read_odd (y z) : evaluate odd (weave y z) = z := by
  funext n
  simp [evaluate,odd,Code.denote,weave_odd]

include h S p

theorem joint_draw (I : C.Internal V) (ha : Coded V a) :
    ∃ F, Coded V F ∧ ∀ y z, evaluate F (weave y z) = draw C a y z := by
  have he : Coded V even := h.double
  have ho : Coded V odd := p.recursive _ (ActualTotalRecursiveIn.succ.comp
    (ActualTotalRecursiveIn.mulConst 2))
  let b := fun i => (a i).pullBit even
  let d := fun j => (C.B j).pullBit odd
  have hb : Coded V b := Syntax.compose h S p.toPullbackClosure he ha
  have hd : Coded V d := Syntax.compose h S p.toPullbackClosure ho I.tests
  have H : Represents V (fun i w => ¬ ∃ j, w ∈ (b (Nat.pair i j)).denote ∧ w ∉ (d j).denote) := by
    apply Represents.neg h
    apply Represents.ex h S p
    apply Represents.and h
    · exact ⟨_,hb,by simp [L,Rn]⟩
    apply Represents.neg h
    exact ⟨_,Compare.reindex h S p hd (r := Rn)
      (p.recursive _ ActualTotalRecursiveIn.right),fun _ _ => Iff.rfl⟩
  obtain ⟨t,ht,Ht⟩ := H
  refine ⟨_,Syntax.compose h S p.toPullbackClosure ht I.decoder,fun y z => ?_⟩
  rw [Syntax.compose_eval,draw]
  apply congrArg (evaluate C.D)
  funext i
  rw [Bool.eq_iff_iff]
  have h₁ := Code.denote_pullBit (s := even) (f := evaluate even) (by simp [evaluate])
  have h₂ := Code.denote_pullBit (s := odd) (f := evaluate odd) (by simp [evaluate])
  simp only [evaluate,decide_eq_true_eq,Ht,not_exists,not_and,not_not]
  simp only [b,d,h₁,h₂,Set.mem_preimage,read_even,read_odd]

theorem event (I : C.Internal V) (ha : Coded V a) (hc : Coded V c)
    {u : Code} (hu : u.raw ∈ V) :
    ∃ b : Code, b.raw ∈ V ∧ ∀ y, Heights.slice b y =
      {z | draw C a y z ∈ u.denote ∧ evaluate c (draw C a y z) = y} := by
  obtain ⟨F,hF,H⟩ := joint_draw h S p I ha
  have he : Coded V even := h.double
  have ht := Syntax.compose h S p.toPullbackClosure hF hc
  obtain ⟨e,he',H'⟩ := Cuts.mismatch h S ht he
  refine ⟨_,S.meet_mem (p.toPullbackClosure.code_pull S hF hu) (S.neg_mem he'),fun y => ?_⟩
  have h₁ := Code.denote_pullBit (s := F) (f := evaluate F) (by simp [evaluate]) u
  ext z
  simp only [Heights.slice,Code.denote_meet,h₁,Set.mem_inter_iff,Set.mem_preimage,
    Set.mem_ofPred_eq,Code.denote,Set.mem_compl_iff,H',ne_eq,not_not,
    Syntax.compose_eval,H,read_even]

theorem zeroTest (m : MeasureTables) (I : C.Internal V)
    (hi : ∀ i, 0 < C.value i ∧ C.value i < 1) (ha : Coded V a) (hc : Coded V c)
    (u : Code) (hu : u.raw ∈ V) :
    ∃ b : Code, b.raw ∈ V ∧ ∀ y, y ∈ b.denote ↔ kernel c C a y u.denote = 0 := by
  obtain ⟨e,he,H⟩ := event h S p I ha hc hu
  obtain ⟨b,hb,Hb⟩ := Heights.zero_code m h S p I hi he
  refine ⟨b,hb,fun y => ?_⟩
  rw [Hb,H,kernel_formula _ _ _ _ u.measurable]

end Conditional
end IU1084.Laws
end

/- GroundTruth.lean -/
/-! The chosen conditional probabilities can be tested simultaneously.
One code in V handles mass one and every cut comparison, so a random
source input cannot land in the exceptional part of the observation law. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace Heights

theorem simultaneous (m : MeasureTables) (h : Ground V) (S : RandomModel V)
    (p : Symmetry V) {C : Cuts} (I : C.Internal V) (hi : ∀ i, 0 < C.value i ∧ C.value i < 1)
    {a : ℕ → Code} (ha : Coded V a) :
    Represents V (fun n y => mass (slice (a (L n)) y) < C.value (Rn n)) := by
  obtain ⟨b,hb,Hb⟩ := box_codes h S p
  let E : Bank V C := ⟨h,S,p,m,I,hi,b,hb,fun i => Set.ext (Hb i)⟩
  obtain ⟨D⟩ := programs E
  obtain ⟨J,hj,H,K⟩ := D.table E
  obtain ⟨f,hf,hf'⟩ := Cover.select h (tape_mem m h) hj ha
    (fun i => D.total E hj K (a i) (Syntax.entry h ha i))
  choose u hu he using fun i => as_rows m h (hf' i).1
  have eq : f = fun i => rows (u i) := funext he
  rw [eq] at hf hf'
  have hc (i) := D.correct E H (hu i) (hf' i).2
  let r (n : ℕ) := Nat.pair (L n) (Nat.pair 0 (Rn n))
  have hr : Rec r := recPair ActualTotalRecursiveIn.left
    (recPair (ActualTotalRecursiveIn.const 0) ActualTotalRecursiveIn.right)
  refine ⟨_,Compare.reindex h S p (flatten h p hf) (p.recursive r hr),fun n y => ?_⟩
  simp only [r,L,Rn,Nat.unpair_pair]
  simpa only [query,box_empty,Set.sdiff_empty] using hc (L n) y 0 (Rn n)

end Heights

namespace Conditional
variable (h : Ground V) (S : RandomModel V) (p : Symmetry V) (m : MeasureTables)
  {c a : ℕ → Code} {C : Cuts} (I : C.Internal V) (hi : ∀ i, 0 < C.value i ∧ C.value i < 1)
  (ha : Coded V a) (hc : Coded V c)

def Accurate (C : Cuts) (a : ℕ → Code) (K : Cantor → Measure Cantor) (y : Cantor) :=
  K y Set.univ = 1 ∧
  ∀ i j, y ∈ (a (Nat.pair i j)).denote ↔ (K y).real (C.B i).denote < C.value j

include h S p m I hi ha hc

theorem agreement_code :
    ∃ e : Code, e.raw ∈ V ∧ ∀ y, y ∈ e.denote ↔ Accurate C a (kernel c C a) y := by
  obtain ⟨F,hF,H⟩ := joint_draw h S p I ha
  have hev : Coded V even := h.double
  obtain ⟨b,hb,Hb⟩ := Cuts.mismatch h S (Syntax.compose h S p.toPullbackClosure hF hc) hev
  obtain ⟨u,hu,Hu⟩ := Heights.zero_code m h S p I hi hb
  have hprob (y) : y ∈ u.denote ↔ kernel c C a y Set.univ = 1 := by
    let A := {z | evaluate c (draw C a y z) = y}
    have hm : MeasurableSet A := ((evaluate_measurable c).comp (draw_right C a y))
      (measurableSet_singleton y)
    have hb' : Heights.slice b y = Aᶜ := by
      ext z
      simp only [Heights.slice,A,Set.mem_ofPred_eq,Hb,Syntax.compose_eval,H,
        read_even,Set.mem_compl_iff,ne_eq]
    rw [Hu,hb',prob_compl_eq_zero_iff hm,kernel_formula _ _ _ _ .univ]
    simp only [Set.mem_univ,true_and,A]
  let g (i) := ((C.B i).pullBit F).meet b.neg
  have hg : Coded V g := Syntax.meets h (Syntax.compose h S p.toPullbackClosure hF I.tests)
    (Syntax.constant h (S.neg_mem hb))
  have he (i y) : Heights.mass (Heights.slice (g i) y) =
      (kernel c C a y).real (C.B i).denote := by
    unfold Heights.mass Measure.real
    rw [kernel_formula _ _ _ _ (C.B i).measurable]
    apply congrArg ENNReal.toReal
    apply congrArg fairHaar
    ext z
    have ht := Code.denote_pullBit (s := F) (f := evaluate F) (by simp [evaluate]) (C.B i)
    simp only [Heights.slice,g,Code.denote_meet,ht,Set.mem_inter_iff,Set.mem_ofPred_eq,
      Set.mem_preimage,H,Code.denote,Set.mem_compl_iff,Hb,Syntax.compose_eval,read_even,
      ne_eq,not_not]
  have hA : Represents V (fun n y => y ∈ (a n).denote) := ⟨a,ha,fun _ _ => Iff.rfl⟩
  obtain ⟨f,hf,Hf⟩ := Represents.iff h hA (Heights.simultaneous m h S p I hi hg)
  refine ⟨_,S.meet_mem hu (S.neg_mem (Syntax.joins h (Syntax.negs h hf))),fun y => ?_⟩
  simp only [Code.denote_meet,Set.mem_inter_iff,hprob,Code.denote,Set.mem_compl_iff,
    Set.mem_iUnion,not_exists,not_not,Hf,he,Accurate]
  apply and_congr_right
  intro _
  exact ⟨fun h' i j => by simpa only [L,Rn,Nat.unpair_pair] using h' (Nat.pair i j),
    fun h' n => by simpa only [L,Rn,Nat.pair_unpair] using h' (L n) (Rn n)⟩

theorem truth (H : ∀ᵐ y ∂law c, Version c C a y) :
    ∃ e : Code, e.raw ∈ V ∧ law c e.denote = 0 ∧
      ∀ y, y ∉ e.denote ↔ Accurate C a (kernel c C a) y := by
  obtain ⟨b,hb,Hb⟩ := agreement_code h S p m I hi ha hc
  refine ⟨b.neg,S.neg_mem hb,?_,fun y => by simp only
    [Code.denote,Set.mem_compl_iff,not_not,Hb]⟩
  change law c b.denoteᶜ = 0
  suffices hh : ∀ᵐ y ∂law c, y ∈ b.denote from ae_iff.mp hh
  filter_upwards [H,kernel_eq c C a H] with y hy he
  rw [Hb,Accurate,he]
  exact ⟨measure_univ,hy⟩

end Conditional
end IU1084.Laws
end

/- AtomicReadout.lean -/
/-! A countable list of candidate profiles, one Borel mask and one decoder,
all in the same model. Keeping the mask handles an empty set of atoms. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

open IU16410

def AtomicReadout (V : ZFSet.{0}) (μ : Measure Cantor) :=
  ∃ q : ℕ → Cantor, graph (fun i => real (q i)) ∈ V ∧
    ∃ D, Coded V D ∧ ∃ r : Code, r.raw ∈ V ∧
      ∀ x, μ {x} ≠ 0 ↔ ∃ i, q i ∈ r.denote ∧ evaluate D (q i) = x

namespace Cuts
variable {C : Cuts}

theorem profiles (h : Ground V) {u : ℕ → ℝ}
    (H : Matrix V (fun n i => u n ≤ μ.real (C.B i).denote)) :
    graph (fun n => real (C.sample μ (u n))) ∈ V := by
  have hm := profile h (C := C) (μ := μ) (u := u) H
  obtain ⟨T,hT,hT'⟩ := H
  let Q (O B i e : ZFSet.{0}) := ∃ x ∈ V, e = pair i x ∧
    (∀ t ∈ x, t ∈ O) ∧ ∀ t ∈ O, t ∈ x ↔ pair i t ∈ B
  apply h.formGraph _ (P := Q ZFSet.omega T)
  · apply h.replacement (Q := fun s => Q (s 2).val (s 3).val (s 1).val (s 0).val)
      (IU16410.push ⟨_,h.infinity⟩ (fun _ => ⟨_,hT⟩))
    · unfold Q
      first_order h
    · exact fun _ _ => Iff.rfl
  · exact hm
  · intro n e _
    have hs : real (C.sample μ (u n)) ⊆ ZFSet.omega := by
      intro x hx
      obtain ⟨j,rfl⟩ := mem_range.mp hx
      exact nat_omega j.val
    have ht (t) (h' : t ∈ ZFSet.omega) :
        t ∈ real (C.sample μ (u n)) ↔ pair (nat n) t ∈ T := by
      obtain ⟨i,rfl⟩ := (omega_iff _).mp h'
      rw [mem_real,sample_bit,hT']
    constructor
    · rintro ⟨x,_,rfl,hx,Hx⟩
      apply congrArg (pair _)
      exact ZFSet.ext fun t => ⟨fun hy => (ht t (hx _ hy)).mpr ((Hx t (hx _ hy)).mp hy),
        fun hy => (Hx t (hs hy)).mpr ((ht t (hs hy)).mp hy)⟩
    · rintro rfl
      exact ⟨_,hm n,rfl,fun _ hh => hs hh,ht⟩

theorem atom_list (m : MeasureTables) (h : Ground V) (S : RandomModel V) (p : Symmetry V)
    (I : C.Internal V) (hi : ∀ i, 0 < C.value i ∧ C.value i < 1)
    {c : ℕ → Code} (hc : Coded V c) : AtomicReadout V (law c) := by
  let : IsProbabilityMeasure (law c) := Conditional.probability c
  obtain ⟨G,H⟩ := C.heights h m p S I hi _
    (Syntax.compose h S p.toPullbackClosure hc I.tests) (fun i => Compare.law_mass c (C.B i))
  obtain ⟨a,ha,he⟩ := diffuse_code h S I H
  refine ⟨_,profiles h (C := C) (μ := law c) (u := G.lo) H.low,C.D,I.decoder,_,
    p.toPullbackClosure.code_pull S I.decoder (S.neg_mem ha),fun x => ?_⟩
  have hp := Code.denote_pullBit (s := C.D) (f := evaluate C.D) (by simp [evaluate]) a.neg
  simp only [hp,Code.denote,he,Set.mem_preimage,Set.mem_compl_iff,Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨i,hi',_⟩ := (C.atom_iff (law c) G x).mp hx
    exact ⟨i,by rw [hi',C.decode]; exact hx,by rw [hi',C.decode]⟩
  · rintro ⟨i,hy,rfl⟩
    exact hy
end Cuts

theorem AtomicReadout.restrict (H : AtomicReadout V μ) (S : RandomModel V)
    (p : PullbackClosure V) {a : Code} (ha : a.raw ∈ V) :
    AtomicReadout V (μ.restrict a.denote) := by
  obtain ⟨q,hq,D,hD,r,hr,he⟩ := H
  refine ⟨q,hq,D,hD,_,S.meet_mem hr (p.code_pull S hD ha),fun x => ?_⟩
  rw [Measure.restrict_apply (measurableSet_singleton _)]
  have hp := Code.denote_pullBit (s := D) (f := evaluate D) (by simp [evaluate]) a
  simp only [Code.denote_meet,hp,Set.mem_inter_iff,Set.mem_preimage]
  constructor
  · intro hx
    have hy : x ∈ a.denote := by
      by_contra hn
      rw [Set.singleton_inter_of_notMem hn,measure_empty] at hx
      exact hx rfl
    rw [Set.singleton_inter_of_mem hy] at hx
    obtain ⟨i,hi,hx'⟩ := (he x).mp hx
    exact ⟨i,⟨hi,hx'.symm ▸ hy⟩,hx'⟩
  · rintro ⟨i,⟨hi,hy⟩,rfl⟩
    rw [Set.singleton_inter_of_mem hy]
    exact (he _).mpr ⟨i,hi,rfl⟩

theorem conditional_atoms (m : MeasureTables) (s : SymmetryInput) (pr : Preservation)
    (h : Ground V) (S : RandomModel V) {C : Cuts} {a c : ℕ → Code} {y}
    (I : C.Internal V) (hi : ∀ i, 0 < C.value i ∧ C.value i < 1)
    (hc : Coded V c) (ha : Coded V a) (hy : y ∈ R V) :
    AtomicReadout (S.ext y) (Conditional.kernel c C a y) := by
  have W := h.extension pr S hy
  have sub := S.ground_subset hy
  let T := W.stage (measureTables m s)
  have J : C.Internal (S.ext y) := ⟨sub I.tests,sub I.decoder⟩
  obtain ⟨f,hf,he⟩ := Conditional.coded_draw W T (s W) J (a := a) (sub ha) (S.self_mem hy)
  obtain ⟨b,hb,hb'⟩ := Conditional.fibre_code W T (c := c) (sub hc) (S.self_mem hy)
  rw [Conditional.kernel,← he,← hb']
  exact (Cuts.atom_list m W T (s W) J hi hf).restrict T (s W).toPullbackClosure hb

end IU1084.Laws
end

/- LawInputs1084.lean -/
/-! Fill the original analytical fields with exactly the retained types.
The other shared inputs to §10.8.4 remain explicit. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}


theorem disintegration_with_truth (m : MeasureTables) (s : SymmetryInput) (pr : Preservation)
    (h : Ground V) (S : RandomModel V) (c : ℕ → Code) (hc : Coded V c) :
    ∃ D : Disintegration V S c,
      (∀ d ∈ R V, Calibration (S.ext d) (D.K d)) ∧
      AtomicReadout V (law c) ∧ (∀ d ∈ R V, AtomicReadout (S.ext d) (D.K d)) ∧
      ∃ C : Cuts, C.Internal V ∧ (∀ i, 0 < C.value i ∧ C.value i < 1) ∧
        ∃ a, Coded V a ∧ D.K = Conditional.kernel c C a ∧
          ∃ e : Code, e.raw ∈ V ∧ law c e.denote = 0 ∧
            (∀ y, y ∉ e.denote ↔ Conditional.Accurate C a D.K y) ∧
            ∀ x ∈ R V, Conditional.Accurate C a D.K (evaluate c x) := by
  obtain ⟨C,I,hi⟩ := LexCuts.exists_internal h S (s h)
  obtain ⟨a,ha,H⟩ := Conditional.version h S (s h) m I hi hc
  let D : Disintegration V S c := {
    K := Conditional.kernel c C a
    measurable := fun _ => Conditional.measurable_kernel c C a
    integral := Conditional.integral c C a H
    zeroTest := Conditional.zeroTest h S (s h) m I hi ha hc
    fibre := fun d hd => ProofTable.fibre m h S (s h).toPullbackClosure hd hc
      (h.extension pr S hd) C a
  }
  obtain ⟨e,he,h0,H'⟩ := Conditional.truth h S (s h) m I hi ha hc H
  refine ⟨D,fun _ hd => Conditional.calibration m s pr h S I hc ha hd,
    Cuts.atom_list m h S (s h) I hi hc,fun _ hd => conditional_atoms m s pr h S I hi hc ha hd,
    C,I,hi,a,ha,rfl,e,he,h0,H',fun _ hx => ?_⟩
  exact (H' _).mp (push_avoids (pull_codes (measureTables m s) s) h hc hx e he h0)

theorem disintegration (m : MeasureTables) (s : SymmetryInput) (pr : Preservation)
    (h : Ground V) (S : RandomModel V) (c : ℕ → Code) (hc : Coded V c) :
    ∃ D : Disintegration V S c, ∀ d ∈ R V, Calibration (S.ext d) (D.K d) := by
  obtain ⟨D,H,_⟩ := disintegration_with_truth m s pr h S c hc
  exact ⟨D,H⟩

theorem lawInputs (m : MeasureTables) (s : SymmetryInput) (pr : Preservation) :
    LawInputs :=
  ⟨law_push m s,disintegration m s pr⟩

theorem distributionInputs (m : MeasureTables) (s : SymmetryInput) (ord : StageOrdinals) :
    DistributionInputs :=
  let k := lawInputs m s (preservation ord)
  ⟨pull_codes (measureTables m s) s,k.push,k.conditional⟩

end IU1084.Laws
end

/- GeneratedStage.lean -/
/-! Real-generated intermediate stages. The least-model property is an
output of reconstruction. No choice of a preexisting intermediate stage or
relative randomness of the given generators is assumed. -/
noncomputable section
namespace IU1084.Laws
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
variable {V : ZFSet.{0}} {μ ν : Measure Cantor}

variable {B W : ZFSet.{0}} {x y : Cantor}

/-- Least among actual countable transitive ZFC models containing V and y. -/
structure Generated (V : ZFSet.{0}) (y : Cantor) (B : ZFSet.{0}) : Prop where
  ground : Ground B
  base : V ⊆ B
  parameter : real y ∈ B
  least : ∀ {N : ZFSet.{0}}, Ground N → V ⊆ N → real y ∈ N → B ⊆ N

theorem Generated.unique (g : Generated V y B) (k : Generated V y W) : B = W :=
  ZFSet.ext fun _ => ⟨fun h => g.least k.ground k.base k.parameter h,
    fun h => k.least g.ground g.base g.parameter h⟩

theorem Generated.trivial (g : Generated V y B) (h : Ground V) :
    B = V ↔ real y ∈ V :=
  ⟨fun he => he ▸ g.parameter,fun hy => g.unique ⟨h,fun _ ht => ht,hy,fun _ sub _ => sub⟩⟩

theorem Generated.reads (pr : Preservation) (h : Ground V) (S : RandomModel V)
    (hx : x ∈ R V) (a : Reads V x y) (b : Reads V y x) :
    Generated V y (S.ext x) := by
  have w := h.extension pr S hx
  exact ⟨w,S.ground_subset hx,a.mem w (S.ground_subset hx) (S.self_mem hx),
    fun g sub hy => g.contains S sub (b.mem g sub hy)⟩

theorem in_one (m : MeasureTables) (s : SymmetryInput) (ord : StageOrdinals)
    (h : Ground V) (w : IU1084.One (measureTables m s) h W) (hy : real y ∈ W) :
    ∃ B, ∃ G : Generated V y B,
      B ⊆ W ∧ (B = V ↔ real y ∈ V) ∧
      (B ≠ V → ∃ d ∈ R V, B = (h.stage (measureTables m s)).ext d ∧
        Reads V y d ∧ Reads V d y) ∧
      (W ≠ B → ∃ z ∈ R B, W = (G.ground.stage (measureTables m s)).ext z) := by
  let k := distributionInputs m s ord
  have pr : Preservation := preservation ord
  let S := h.stage (measureTables m s)
  by_cases h0 : real y ∈ V
  · let G : Generated V y V := ⟨h,fun _ hx => hx,h0,fun _ sub _ => sub⟩
    exact ⟨V,G,w.sub,G.trivial h,fun hn => (hn rfl).elim,fun hn => w.resolve_left hn⟩
  obtain ⟨d,hd,a,b⟩ := IU1084.One.factor k h w hy h0
  have G := Generated.reads pr h S hd b a
  have sub := G.least (w.ground pr) w.sub hy
  have lower : IU1084.One (measureTables m s) h (S.ext d) := .inr ⟨d,hd,rfl⟩
  have upper := intermediate k pr lower w sub
  exact ⟨_,G,sub,G.trivial h,fun _ => ⟨d,hd,rfl,a,b⟩,fun hn => upper.resolve_left hn⟩

theorem readout_factorization (m : MeasureTables) (s : SymmetryInput) (ord : StageOrdinals)
    (h : Ground V) (S : RandomModel V) (hx : x ∈ R V) {c : ℕ → Code} (hc : Coded V c) :
    let y := evaluate c x
    ∃ B, Generated V y B ∧ B ⊆ S.ext x ∧
      (B = V ↔ real y ∈ V) ∧ (S.ext x = B ↔ real x ∈ B) ∧
      (B ≠ V → ∃ d ∈ R V, B = S.ext d ∧ Reads V y d ∧ Reads V d y) ∧
      (S.ext x ≠ B → ∀ T : RandomModel B, ∃ z ∈ R B, S.ext x = T.ext z) := by
  have w : IU1084.One (measureTables m s) h (S.ext x) :=
    .inr ⟨_,hx,congrArg (fun T : RandomModel V => T.ext x) (S.unique _)⟩
  have hy := (w.ground (preservation ord)).evaluate c (S.ground_subset hx hc) (S.self_mem hx)
  obtain ⟨B,G,sub,e,lo,up⟩ := in_one m s ord h w hy
  refine ⟨B,G,sub,e,⟨fun he => he ▸ S.self_mem hx,fun h' => ?_⟩,?_,?_⟩
  · exact ZFSet.ext fun _ => ⟨fun ht => G.ground.contains S G.base h' ht,fun ht => sub ht⟩
  · intro hn
    obtain ⟨d,hd,he,a,b⟩ := lo hn
    exact ⟨d,hd,he.trans (congrArg (fun T : RandomModel V => T.ext d) (RandomModel.unique _ S)),a,b⟩
  · intro hn T
    obtain ⟨z,hz,he⟩ := up hn
    exact ⟨z,hz,he.trans (congrArg (fun U : RandomModel B => U.ext z) (RandomModel.unique _ T))⟩

end IU1084.Laws
end
