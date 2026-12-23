module
public import EntropyEnvelope
import all EntropyEnvelope
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.Normed.Group.FunctionSeries

public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Classical Topology

namespace InvariantsUniversality.Transport.InvariantEntropy

variable {Ω : Type*} [MeasurableSpace Ω]

def equClass (R : Ω → Ω → Prop) (x : Ω) : Set Ω := {y | R x y}

abbrev ClassFamily (R : Ω → Ω → Prop) := ↥(range (equClass R))

abbrev PositiveClass (R : Ω → Ω → Prop) (ν : Measure Ω) :=
  {C : ClassFamily R // 0 < ν C.val}

abbrev SharedClass (R : Ω → Ω → Prop) (μ ν : Measure Ω) :=
  {C : PositiveClass R ν // 0 < μ C.val.val}

def sharedCell {R : Ω → Ω → Prop} {μ ν : Measure Ω} (i : SharedClass R μ ν) : Set Ω :=
  i.val.val.val

theorem class_is_measurable {R : Ω → Ω → Prop}
    (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2}) (x : Ω) : MeasurableSet (equClass R x) :=
  hR.preimage measurable_prodMk_left

omit [MeasurableSpace Ω] in
theorem equClass_equal_of_rel {R : Ω → Ω → Prop} (h : Equivalence R) {x y : Ω}
    (hxy : R x y) : equClass R x = equClass R y := by
  ext z
  exact ⟨fun hx => h.trans (h.symm hxy) hx,fun hy => h.trans hxy hy⟩

omit [MeasurableSpace Ω] in
theorem classFamily_pairwiseDisjoint {R : Ω → Ω → Prop} (h : Equivalence R) :
    Pairwise (fun C D : ClassFamily R => Disjoint C.val D.val) := by
  intro C D hCD
  obtain ⟨x,hx⟩ := C.property
  obtain ⟨y,hy⟩ := D.property
  rw [← hx,← hy]
  apply Set.disjoint_left.2
  intro z hxz hyz
  exact hCD (Subtype.ext (hx.symm.trans ((equClass_equal_of_rel h (h.trans hxz (h.symm hyz))).trans hy)))

theorem countable_positive_classes {R : Ω → Ω → Prop}
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    (ν : Measure Ω) [SFinite ν] : Countable (PositiveClass R ν) := by
  refine (Measure.countable_meas_pos_of_disjoint_iUnion (μ:=ν) (As:=fun C : ClassFamily R => C.val)
    (fun C => ?_) (classFamily_pairwiseDisjoint h)).to_subtype
  obtain ⟨x,hx⟩ := C.property
  exact hx ▸ class_is_measurable hR x

theorem sharedCell_measurable {R : Ω → Ω → Prop}
    (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    {μ ν : Measure Ω} (i : SharedClass R μ ν) : MeasurableSet (sharedCell i) := by
  obtain ⟨x,hx⟩ := i.val.val.property
  change MeasurableSet i.val.val.val
  rw [← hx]
  exact class_is_measurable hR x

theorem countable_shared_classes {R : Ω → Ω → Prop}
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    (μ ν : Measure Ω) [SFinite ν] : Countable (SharedClass R μ ν) := by
  let := countable_positive_classes h hR ν
  infer_instance

theorem sharedCell_pairwiseDisjoint {R : Ω → Ω → Prop} (h : Equivalence R) (μ ν : Measure Ω) :
    Pairwise (fun C D : SharedClass R μ ν => Disjoint (sharedCell C) (sharedCell D)) := by
  intro C D hCD
  exact classFamily_pairwiseDisjoint h (fun hh => hCD (Subtype.ext (Subtype.ext hh)))

private theorem sharedCell_complete {R : Ω → Ω → Prop}
    (h : Equivalence R) {μ ν : Measure Ω} (i : SharedClass R μ ν) {x y : Ω}
    (hx : x ∈ sharedCell i) (hy : y ∈ sharedCell i) : R x y := by
  obtain ⟨z,hz⟩ := i.val.val.property
  change x ∈ i.val.val.val at hx
  change y ∈ i.val.val.val at hy
  rw [← hz] at hx hy
  exact h.trans (h.symm hx) hy

private theorem sharedCell_saturated {R : Ω → Ω → Prop}
    (h : Equivalence R) {μ ν : Measure Ω} (i : SharedClass R μ ν) {x y : Ω} (hxy : R x y) :
    x ∈ sharedCell i ↔ y ∈ sharedCell i := by
  obtain ⟨z,hz⟩ := i.val.val.property
  change x ∈ i.val.val.val ↔ y ∈ i.val.val.val
  rw [← hz]
  exact ⟨fun hx => h.trans hx hxy,fun hy => h.trans hy (h.symm hxy)⟩

def positiveClassBand {R : Ω → Ω → Prop} (μ ν : Measure Ω) : Set (Ω×Ω) :=
  ⋃ i : SharedClass R μ ν, sharedCell i ×ˢ sharedCell i

theorem positiveClassBand_measurable {R : Ω → Ω → Prop} (h : Equivalence R)
    (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2}) (μ ν : Measure Ω) [SFinite ν] :
    MeasurableSet (positiveClassBand (R:=R) μ ν) := by
  let := countable_shared_classes h hR μ ν
  exact MeasurableSet.iUnion fun i => (sharedCell_measurable hR i).prod (sharedCell_measurable hR i)

theorem equivalence_ae_positive_class_band {R : Ω → Ω → Prop}
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    (μ ν : Measure Ω) [SFinite ν] :
    ∀ᵐ z ∂μ.prod ν, R z.1 z.2 ↔ z ∈ positiveClassBand (R:=R) μ ν := by
  let S := positiveClassBand (R:=R) μ ν
  let E : Set (Ω×Ω) := {z | R z.1 z.2}
  have hSE : S ⊆ E := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact sharedCell_complete h i hi.1 hi.2
  let := countable_positive_classes h hR ν
  let T : Set Ω := ⋃ C : PositiveClass R ν, if μ C.val.val = 0 then C.val.val else ∅
  have hT : μ T = 0 :=
    measure_iUnion_null fun i => by split <;> simp_all
  have ho : ∀ᵐ x ∂μ, x ∉ T := ae_iff.mpr (by simpa using hT)
  have hF : ∀ᵐ z ∂μ.prod ν, z ∈ (E \ S)ᶜ := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hR.diff (positiveClassBand_measurable h hR μ ν)).compl).mpr
    filter_upwards [ho] with x hx
    by_cases hν : ν (equClass R x) = 0
    · have hy : ∀ᵐ y ∂ν, y ∉ equClass R x := ae_iff.mpr (by simpa using hν)
      exact hy.mono fun y hyn hz => hyn hz.1
    · let C : PositiveClass R ν := ⟨⟨equClass R x,mem_range_self x⟩,pos_iff_ne_zero.mpr hν⟩
      have hμ : μ C.val.val ≠ 0 := by
        intro hm
        exact hx (mem_iUnion.mpr ⟨C,by rw [ite_eq_left hm]; exact h.refl x⟩)
      let D : SharedClass R μ ν := ⟨C,pos_iff_ne_zero.mpr hμ⟩
      exact Eventually.of_forall fun y hz => hz.2 (mem_iUnion.mpr ⟨D,h.refl x,hz.1⟩)
  exact hF.mono fun z hz => ⟨fun hrel => by
    by_contra hc
    exact hz ⟨hrel,hc⟩,fun hm => hSE hm⟩

noncomputable def commonClassCode {R : Ω → Ω → Prop} (μ ν : Measure Ω) (x : Ω) :
    Option (SharedClass R μ ν) :=
  if h : ∃ i : SharedClass R μ ν, x ∈ sharedCell i then some (Classical.choose h) else none

theorem commonClassCode_eq_some {R : Ω → Ω → Prop} (h : Equivalence R) (μ ν : Measure Ω)
    (x : Ω) (i : SharedClass R μ ν) : commonClassCode (R:=R) μ ν x = some i ↔ x ∈ sharedCell i := by
  unfold commonClassCode
  split
  · rename_i he
    constructor
    · intro hE
      rw [← Option.some.inj hE]
      exact Classical.choose_spec he
    · intro hm
      congr 1
      by_contra hn
      exact Set.disjoint_left.mp (sharedCell_pairwiseDisjoint h μ ν hn) (Classical.choose_spec he) hm
  · rename_i he
    exact ⟨(fun hf => by cases hf),fun hi => (he ⟨i,hi⟩).elim⟩

theorem commonClassCode_eq_none {R : Ω → Ω → Prop} (μ ν : Measure Ω) (x : Ω) :
    commonClassCode (R:=R) μ ν x = none ↔ ∀ i : SharedClass R μ ν, x ∉ sharedCell i := by
  unfold commonClassCode
  by_cases h : ∃ i : SharedClass R μ ν, x ∈ sharedCell i
  · rw [dite_eq_left h]
    exact ⟨(fun hf => by cases hf),fun h' => ((h' (Classical.choose h)) (Classical.choose_spec h)).elim⟩
  · rw [dite_eq_right h]
    exact ⟨fun _ => not_exists.mp h,fun _ => rfl⟩

theorem commonClassCode_invariant {R : Ω → Ω → Prop} (h : Equivalence R) (μ ν : Measure Ω)
    {x y : Ω} (hr : R x y) : commonClassCode (R:=R) μ ν x = commonClassCode (R:=R) μ ν y := by
  cases hx : commonClassCode (R:=R) μ ν x with
  | none =>
    have hx' := (commonClassCode_eq_none μ ν x).mp hx
    exact ((commonClassCode_eq_none μ ν y).mpr fun i hi => hx' i ((sharedCell_saturated h i hr).mpr hi)).symm
  | some i =>
    exact ((commonClassCode_eq_some h μ ν y i).mpr
      ((sharedCell_saturated h i hr).mp ((commonClassCode_eq_some h μ ν x i).mp hx))).symm

theorem commonClassCode_measurable {R : Ω → Ω → Prop} (h : Equivalence R)
    (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2}) (μ ν : Measure Ω) [SFinite ν] :
    @Measurable Ω (Option (SharedClass R μ ν)) _ ⊤ (commonClassCode (R:=R) μ ν) := by
  let := countable_shared_classes h hR μ ν
  have one (i : Option (SharedClass R μ ν)) : MeasurableSet (commonClassCode (R:=R) μ ν ⁻¹' {i}) := by
    cases i with
    | none =>
      have e : commonClassCode (R:=R) μ ν ⁻¹' {none} = (⋃ i : SharedClass R μ ν,sharedCell i)ᶜ := by
        ext x
        simp only [mem_preimage,mem_singleton_iff,mem_compl_iff,mem_iUnion,not_exists]
        exact commonClassCode_eq_none μ ν x
      rw [e]
      exact (MeasurableSet.iUnion fun i => sharedCell_measurable hR i).compl
    | some i =>
      have e : commonClassCode (R:=R) μ ν ⁻¹' {some i} = sharedCell i := by
        ext x
        exact commonClassCode_eq_some h μ ν x i
      rw [e]
      exact sharedCell_measurable hR i
  intro s _
  rw [show s = ⋃ i : s, {i.val} by ext z; simp]
  rw [preimage_iUnion]
  exact MeasurableSet.iUnion fun i => one i.val

#print axioms equivalence_ae_positive_class_band
#print axioms commonClassCode_measurable
#print axioms commonClassCode_invariant
section Scalar
noncomputable def diagonalDisc (k p q t : ℝ) : ℝ :=
  t^2+2*t*k*(p+q)+k^2*(p-q)^2

noncomputable def diagonalRoot (k p q t : ℝ) : ℝ :=
  (2*k*p*q)/(t+k*(p+q)+Real.sqrt (diagonalDisc k p q t))

theorem diagonalRoot_continuousOn (k p q : ℝ) (hk : 0 < k) (hp : 0 < p) (hq : 0 < q) :
    ContinuousOn (diagonalRoot k p q) (Ici 0) := by
  apply continuousOn_const.div
  · unfold diagonalDisc
    fun_prop
  · intro t ht
    have ht' : 0 ≤ t := ht
    positivity

theorem diagonalRoot_exact (k p q t : ℝ)
    (hk : 0 < k) (hp : 0 < p) (hq : 0 < q) (ht : 0 ≤ t) :
    0 < diagonalRoot k p q t ∧ diagonalRoot k p q t ≤ min p q ∧
      t * diagonalRoot k p q t = k*(p-diagonalRoot k p q t)*(q-diagonalRoot k p q t) := by
  let s := t+k*(p+q)
  let r := Real.sqrt (diagonalDisc k p q t)
  let D := s+r
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : 0 < s := by dsimp [s]; positivity
  have hD : 0 < D := add_pos_of_pos_of_nonneg hs hr
  have hδ : 0 ≤ diagonalDisc k p q t := by dsimp [diagonalDisc]; positivity
  have hsqr : r^2 = s^2-4*k^2*p*q := by
    calc
      _ = diagonalDisc k p q t := Real.sq_sqrt hδ
      _ = _ := by dsimp [diagonalDisc,s]; ring
  have hΔ : k^2*(p-q)^2 ≤ diagonalDisc k p q t := by
    dsimp [diagonalDisc]
    have h1 : 0 ≤ 2*t*k*(p+q) := by positivity
    linarith [sq_nonneg t]
  have hx : k*(p-q) ≤ r := by
    by_contra! h
    have h1 := mul_lt_mul_of_pos_right (sub_pos.mpr h)
      (by linarith : 0 < k*(p-q)+r)
    have hr2 : r^2 = diagonalDisc k p q t := Real.sq_sqrt hδ
    nlinarith [h1]
  have hy : k*(q-p) ≤ r := by
    by_contra! h
    have h1 := mul_lt_mul_of_pos_right (sub_pos.mpr h)
      (by linarith : 0 < k*(q-p)+r)
    have hr2 : r^2 = diagonalDisc k p q t := Real.sq_sqrt hδ
    nlinarith [h1]
  change 0 < (2*k*p*q)/D ∧ (2*k*p*q)/D ≤ min p q ∧
    t * ((2*k*p*q)/D) = k*(p-(2*k*p*q)/D)*(q-(2*k*p*q)/D)
  refine ⟨div_pos (by positivity) hD,le_min ?_ ?_,?_⟩
  · have hd : 2*k*q ≤ D := by dsimp [D,s]; linarith
    apply (div_le_iff₀ hD).mpr
    nlinarith [mul_le_mul_of_nonneg_left hd hp.le]
  · have hd : 2*k*p ≤ D := by dsimp [D,s]; linarith
    apply (div_le_iff₀ hD).mpr
    nlinarith [mul_le_mul_of_nonneg_left hd hq.le]
  · field_simp [hD.ne']
    have hSq := congrArg (fun v : ℝ => k*p*q*v) hsqr
    dsimp [D,s] at *
    nlinarith [hSq]

theorem diagonalRoot_lt_min (k p q t : ℝ)
    (hk : 0 < k) (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) :
    diagonalRoot k p q t < min p q := by
  obtain ⟨hd,hm,he⟩ := diagonalRoot_exact k p q t hk hp hq ht.le
  refine lt_of_le_of_ne hm ?_
  intro ha
  rw [ha] at he
  rcases le_total p q with h | h
  · rw [min_eq_left h,sub_self,mul_zero,zero_mul] at he
    exact (mul_ne_zero ht.ne' hp.ne') he
  · rw [min_eq_right h,sub_self,mul_zero] at he
    exact (mul_ne_zero ht.ne' hq.ne') he

theorem diagonalRoot_at_zero (k p q : ℝ) (hk : 0 < k) (hp : 0 < p) (hq : 0 < q) :
    diagonalRoot k p q 0 = min p q := by
  obtain ⟨_,hm,he⟩ := diagonalRoot_exact k p q 0 hk hp hq le_rfl
  rw [zero_mul, mul_assoc] at he
  have h := (mul_eq_zero.mp he.symm).resolve_left hk.ne'
  rcases mul_eq_zero.mp h with h' | h'
  · have hi : diagonalRoot k p q 0 = p := by linarith
    apply le_antisymm hm
    exact (min_le_left p q).trans_eq hi.symm
  · have hi : diagonalRoot k p q 0 = q := by linarith
    apply le_antisymm hm
    exact (min_le_right p q).trans_eq hi.symm

theorem diagonalRoot_unique (k p q t : ℝ) (hk : 0 < k) (hp : 0 < p) (hq : 0 < q) (ht : 0 < t)
    (d : ℝ) (_hd : 0 ≤ d) (hd' : d ≤ min p q) (he : t*d = k*(p-d)*(q-d)) :
    d = diagonalRoot k p q t := by
  let a := diagonalRoot k p q t
  obtain ⟨_,ha',hae⟩ := diagonalRoot_exact k p q t hk hp hq ht.le
  have compare {r s' : ℝ} (hs : s' ≤ min p q) (hle : r < s')
      (her : t*r = k*(p-r)*(q-r)) (hes : t*s' = k*(p-s')*(q-s')) : False := by
    have h₁ : p-s' ≤ p-r := by linarith
    have h₂ : q-s' ≤ q-r := by linarith
    have h₃ : 0 ≤ p-s' := sub_nonneg.mpr (hs.trans (min_le_left _ _))
    have h₅ := mul_le_mul h₁ h₂ (sub_nonneg.mpr (hs.trans (min_le_right _ _))) (h₃.trans h₁)
    have hh := mul_le_mul_of_nonneg_left h₅ hk.le
    rw [← mul_assoc,← mul_assoc,← hes,← her] at hh
    exact (not_le_of_gt (mul_lt_mul_of_pos_left hle ht)) hh
  rcases lt_trichotomy d a with h | h | h
  · exact (compare ha' h he hae).elim
  · exact h
  · exact (compare hd' h hae he).elim

#print axioms diagonalRoot_exact
#print axioms diagonalRoot_unique
end Scalar
section ScalarBalance

variable {I : Type*}

theorem countable_scalar_balance (k : ℝ) (hk : 0 < k) (p q : I → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (sp : Summable p) (sq : Summable q) (hp1 : (∑' i,p i) ≤ 1) (hq1 : (∑' i,q i) ≤ 1) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t+(∑' i,diagonalRoot k (p i) (q i) t)=1 := by
  let m (i : I) := min (p i) (q i)
  let M := ∑' i,m i
  let d (t : ℝ) (i : I) := diagonalRoot k (p i) (q i) t
  have hm (i : I) : 0 < m i := lt_min (hp i) (hq i)
  have sm : Summable m := sp.of_nonneg_of_le (fun i => (hm i).le) fun _ => min_le_left _ _
  have hmP : M ≤ ∑' i,p i := sm.tsum_le_tsum (fun _ => min_le_left _ _) sp
  have hmQ : M ≤ ∑' i,q i := sm.tsum_le_tsum (fun _ => min_le_right _ _) sq
  have hM : M ≤ 1 := hmP.trans hp1
  have hb (t : ℝ) (ht : 0 ≤ t) (i : I) : 0 ≤ d t i ∧ d t i ≤ m i :=
    let h₀ := diagonalRoot_exact k (p i) (q i) t hk (hp i) (hq i) ht
    ⟨h₀.1.le,h₀.2.1⟩
  have sd (t : ℝ) (ht : 0 ≤ t) : Summable (d t) :=
    sm.of_nonneg_of_le (fun i => (hb t ht i).1) (fun i => (hb t ht i).2)
  have h0 (i : I) : d 0 i = m i := diagonalRoot_at_zero k (p i) (q i) hk (hp i) (hq i)
  let b (t : ℝ) := t+(∑' i,d t i)
  have b0 : b 0 = M := by simp [b,M,h0]
  have b1 : 1 ≤ b 1 := by
    have h : 0 ≤ (∑' i,d 1 i) := tsum_nonneg (fun i => (hb 1 zero_le_one i).1)
    exact le_add_of_nonneg_right h
  have bC : ContinuousOn b (Ici 0) := by
    refine continuous_id.continuousOn.add (continuousOn_tsum ?_ sm ?_)
    · intro i
      exact diagonalRoot_continuousOn k (p i) (q i) hk (hp i) (hq i)
    · intro i t ht
      rw [Real.norm_eq_abs,abs_of_nonneg (hb t ht i).1]
      exact (hb t ht i).2
  have getInterval : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ b s < 1 := by
    by_cases hlt : M < 1
    · exact ⟨0,le_rfl,zero_le_one,b0.trans_lt hlt⟩
    · have heq : M = 1 := le_antisymm hM (le_of_not_gt hlt)
      obtain ⟨i⟩ : Nonempty I := by
        by_contra! hi
        let := hi
        simp [M] at heq
      have pd (j : I) : p j = m j := by
        have hZ : (∑' j,(p j-m j)) = 0 := by
          rw [sp.tsum_sub sm]
          change (∑' j,p j)-M = 0
          rw [heq]
          exact sub_eq_zero.mpr (le_antisymm hp1 (heq ▸ hmP))
        have hnn (j : I) : 0 ≤ p j-m j := sub_nonneg.mpr (min_le_left _ _)
        have hv := (sp.sub sm).le_tsum j (fun a _ => hnn a)
        change p j-m j ≤ (∑' a,(p a-m a)) at hv
        rw [hZ] at hv
        linarith [hnn j]
      have qd (j : I) : q j = m j := by
        have hZ : (∑' j,(q j-m j)) = 0 := by
          rw [sq.tsum_sub sm]
          change (∑' j,q j)-M = 0
          rw [heq]
          exact sub_eq_zero.mpr (le_antisymm hq1 (heq ▸ hmQ))
        have hnn (j : I) : 0 ≤ q j-m j := sub_nonneg.mpr (min_le_right _ _)
        have hv := (sq.sub sm).le_tsum j (fun a _ => hnn a)
        change q j-m j ≤ (∑' a,(q a-m a)) at hv
        rw [hZ] at hv
        linarith [hnn j]
      have hdC : Tendsto (fun t => d t i) (𝓝[>] 0) (𝓝 (m i)) := by
        rw [← h0 i]
        exact ((diagonalRoot_continuousOn k (p i) (q i) hk (hp i) (hq i) (0:ℝ)
          (le_refl 0)).tendsto).mono_left (nhdsWithin_mono 0 fun _ h => h.le)
      have hi : ∀ᶠ t : ℝ in 𝓝[>] 0, m i/2 < d t i := hdC
        (Ioi_mem_nhds (by linarith [hm i]))
      have ht1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
      have ht2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < m i/(2*k) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (div_pos (hm i) (mul_pos two_pos hk)))
      have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      have htN : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 ∧ t < m i/(2*k) ∧ m i/2 < d t i := by
        filter_upwards [hpos,ht1,ht2,hi] with t a b c d
          using And.intro a ⟨b,c,d⟩
      obtain ⟨t,ht,hOne,htSm,hDi⟩ := htN.exists
      refine ⟨t,ht.le,hOne.le,?_⟩
      have hrt : t < m i-d t i := by
        have hh := (diagonalRoot_exact k (p i) (q i) t hk (hp i) (hq i) ht.le).2.2
        change t*d t i = k*(p i-d t i)*(q i-d t i) at hh
        rw [pd i,qd i] at hh
        have hTs : k*t < d t i := by
          have htB := (lt_div_iff₀ (show 0 < 2*k by positivity)).mp htSm
          linarith
        by_contra! hN
        have hR : 0 ≤ m i-d t i := sub_nonneg.mpr (hb t ht.le i).2
        have hR2 := mul_le_mul hN hN hR ht.le
        nlinarith [mul_le_mul_of_nonneg_left hR2 hk.le,mul_lt_mul_of_pos_left hTs ht]
      have hh (j : I) : 0 ≤ m j-d t j := sub_nonneg.mpr (hb t ht.le j).2
      have hhS := (sm.sub (sd t ht.le)).le_tsum i (fun j _ => hh j)
      change m i-d t i ≤ ∑' j,(m j-d t j) at hhS
      rw [sm.tsum_sub (sd t ht.le)] at hhS
      change m i-d t i ≤ M-(∑' j,d t j) at hhS
      unfold b
      linarith
  obtain ⟨s,hs,hs1,hsB⟩ := getInterval
  have hQ : Icc (b s) (b 1) ⊆ b '' Icc s 1 := intermediate_value_Icc hs1
    (bC.mono fun _ ht => hs.trans ht.1)
  obtain ⟨t,ht,htB⟩ := hQ (show (1:ℝ) ∈ Icc (b s) (b 1) from ⟨hsB.le,b1⟩)
  have hn : t ≠ 0 := by
    intro hEq
    have hsZ : s = 0 := le_antisymm (hEq ▸ ht.1) hs
    exact hsB.ne (hsZ.trans hEq.symm ▸ htB)
  exact ⟨t,lt_of_le_of_ne (hs.trans ht.1) hn.symm,ht.2,htB⟩

theorem diagonalRoot_cold_error (k p q t : ℝ)
    (hk : 0 < k) (hp : 0 < p) (hq : 0 < q) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hp1 : p ≤ 1) :
    (min p q-diagonalRoot k p q t)^2 ≤ 1/k := by
  let d := diagonalRoot k p q t
  let m := min p q
  obtain ⟨hd,hm,he⟩ := diagonalRoot_exact k p q t hk hp hq ht
  have hM : 0 ≤ m-d := sub_nonneg.mpr hm
  have h1 : m-d ≤ p-d := by exact sub_le_sub_right (min_le_left _ _) _
  have h2 : m-d ≤ q-d := by exact sub_le_sub_right (min_le_right _ _) _
  have h := mul_le_mul h1 h2 hM (hM.trans h1)
  apply (le_div_iff₀ hk).mpr
  have hpD : d ≤ 1 := hm.trans ((min_le_left _ _).trans hp1)
  nlinarith [mul_le_mul_of_nonneg_left h hk.le,mul_le_mul ht1 hpD hd.le zero_le_one]

#print axioms countable_scalar_balance
#print axioms diagonalRoot_cold_error
end ScalarBalance
open InvariantsUniversality.Transport.EntropyEnvelope

section Gibbs
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

noncomputable def entropyConvex (x : ℝ) := x*Real.log x+1-x

theorem entropyConvex_eq_zero_iff {x : ℝ} (hx : 0 ≤ x) :
    entropyConvex x = 0 ↔ x = 1 := by
  constructor
  · intro hz
    by_contra h1
    rcases hx.eq_or_lt with he | hp
    · simp [← he,entropyConvex] at hz
    · have hi : x⁻¹ ≠ 1 := fun hi => h1 (inv_eq_one.mp hi)
      have hl := Real.log_lt_sub_one_of_pos (inv_pos.mpr hp) hi
      rw [Real.log_inv] at hl
      have hh := mul_lt_mul_of_pos_left hl hp
      rw [mul_sub,mul_inv_cancel₀ hp.ne',mul_one] at hh
      dsimp [entropyConvex] at hz
      linarith
  · intro h1
    simp [h1,entropyConvex]

theorem entropyConvex_tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    entropyConvex a - entropyConvex b - Real.log b*(a-b) = b * entropyConvex (a/b) := by
  rcases ha.eq_or_lt with h0 | hp
  · rw [← h0]
    simp [entropyConvex]
    ring
  · have h := Real.log_div hp.ne' hb.ne'
    simp only [entropyConvex,h]
    field_simp [hb.ne']
    ring

private theorem entropyConvex_measurable : Measurable entropyConvex :=
  ((measurable_id.mul Real.measurable_log).add measurable_const).sub measurable_id

private theorem integrable_actual_entropy_convex {Z : Type*} [MeasurableSpace Z]
    (p P : Measure Z) [IsFiniteMeasure p] [IsFiniteMeasure P] (hAc : p ≪ P)
    (hFin : probabilityRelativeEntropy p P ≠ ∞) :
    Integrable (fun z => entropyConvex ((p.rnDeriv P z).toReal)) P ∧
    (∫ z,entropyConvex ((p.rnDeriv P z).toReal) ∂P) = (probabilityRelativeEntropy p P).toReal := by
  let a (z : Z) := entropyConvex ((p.rnDeriv P z).toReal)
  have ha : ∀ z, 0 ≤ a z := fun z => entropy_log_term_nonneg _ ENNReal.toReal_nonneg
  have ma : Measurable a := entropyConvex_measurable.comp (Measure.measurable_rnDeriv p P).ennreal_toReal
  have e : probabilityRelativeEntropy p P = ∫⁻ z,ENNReal.ofReal (a z) ∂P := by
    rw [probabilityRelativeEntropy,ite_eq_left hAc]
    rfl
  refine ⟨?_,?_⟩
  · have hi := integrable_toReal_of_lintegral_ne_top ma.ennreal_ofReal.aemeasurable (e ▸ hFin)
    simpa only [ENNReal.toReal_ofReal (ha _)] using hi
  · change (∫ z,a z ∂P) = (probabilityRelativeEntropy p P).toReal
    rw [e,← integral_toReal ma.ennreal_ofReal.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (ha _)]

/-- For a bounded normalized positive Gibbs density the actual objective
minus its linear price is the nonnegative integrated tangent remainder.
No regular conditional law or topological assumptions are used. -/
theorem gibbs_finite_objective_exact
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : EntropyCouplings μ ν)
    (c : A×B → ℝ) (mc : Measurable c) (W : ℝ) (hc : ∀ z, 0 ≤ c z ∧ c z ≤ W)
    (f : A → ℝ) (g : B → ℝ) (fi : Integrable f μ) (gi : Integrable g ν)
    (ε : ℝ) (he : 0 < ε)
    (b : A×B → ℝ) (mb : Measurable b) (Bmax : ℝ)
    (hb : ∀ z, 0 < b z ∧ b z ≤ Bmax)
    (hG : ∀ᵐ z ∂μ.prod ν, f z.1+g z.2=c z+ε*Real.log (b z))
    (hOne : (∫ z,b z ∂μ.prod ν) = 1)
    (hAc : p.val ≪ μ.prod ν)
    (hFin : probabilityRelativeEntropy p.val (μ.prod ν) ≠ ∞) :
    let P := μ.prod ν
    let a (z : A×B) := (p.val.rnDeriv P z).toReal
    let r (z : A×B) := ε*b z*entropyConvex (a z / b z)
    Integrable r P ∧
    (∫ z,c z ∂p.val) + ε*(probabilityRelativeEntropy p.val P).toReal =
      (∫ x,f x ∂μ)+(∫ y,g y ∂ν)+(∫ z,r z ∂P) ∧
    (0 ≤ ∫ z,r z ∂P) ∧
    ((∫ z,r z ∂P) = 0 ↔ a =ᵐ[P] b) := by
  let P := μ.prod ν
  let a (z : A×B) := (p.val.rnDeriv P z).toReal
  let r (z : A×B) := ε*b z*entropyConvex (a z / b z)
  let rw' (z : A×B) := a z*c z+ε*entropyConvex (a z)-
    a z*(f z.1+g z.2)-ε*(1-b z)
  have hPm : IsProbabilityMeasure p.val := by
    constructor
    rw [← Measure.fst_univ,p.property.1,measure_univ]
  have ci : Integrable c p.val := Integrable.of_bound mc.aestronglyMeasurable W
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hc z).1]; exact (hc z).2)
  have bi : Integrable b P := Integrable.of_bound mb.aestronglyMeasurable Bmax
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hb z).1.le]; exact (hb z).2)
  obtain ⟨iA,hA⟩ := integrable_actual_entropy_convex p.val P hAc hFin
  obtain ⟨iS,hS⟩ := entropy_marginal_sum_integral p fi gi
  have hcA : Integrable (fun z => a z*c z) P := (integrable_toReal_rnDeriv_mul_iff hAc).mpr ci
  have hsA : Integrable (fun z => a z*(f z.1+g z.2)) P :=
    (integrable_toReal_rnDeriv_mul_iff hAc).mpr iS
  have hiDiff : Integrable (fun z => ε*(1-b z)) P := ((integrable_const (1:ℝ)).sub bi).const_mul _
  have hri : Integrable rw' P := ((hcA.add (iA.const_mul ε)).sub hsA).sub hiDiff
  have hrW : r =ᵐ[P] rw' := hG.mono fun z hg => by
    have h := entropyConvex_tangent (a:=a z) (b:=b z) ENNReal.toReal_nonneg (hb z).1
    dsimp only [r,rw']
    rw [hg,mul_assoc,← h]
    dsimp only [entropyConvex]
    ring
  have hrI : Integrable r P := hri.congr hrW.symm
  have hrN (z : A×B) : 0 ≤ r z := mul_nonneg (mul_nonneg he.le (hb z).1.le)
    (entropy_log_term_nonneg _ (div_nonneg ENNReal.toReal_nonneg (hb z).1.le))
  have hr0 : (∫ z,r z ∂P) = 0 ↔ a =ᵐ[P] b := by
    rw [integral_eq_zero_iff_of_nonneg hrN hrI]
    constructor
    · intro h0
      refine h0.mono fun z hz => ?_
      change ε*b z*entropyConvex (a z/b z) = 0 at hz
      have h := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero he.ne' (hb z).1.ne')
      exact (div_eq_iff (hb z).1.ne').mp ((entropyConvex_eq_zero_iff
        (div_nonneg ENNReal.toReal_nonneg (hb z).1.le)).mp h) |>.trans (one_mul (b z))
    · intro h0
      exact h0.mono fun z hz => by
        change ε*b z*entropyConvex (a z/b z) = 0
        rw [hz,div_self (hb z).1.ne',(entropyConvex_eq_zero_iff zero_le_one).mpr rfl,mul_zero]
  refine ⟨hrI,?_,integral_nonneg hrN,hr0⟩
  rw [integral_congr_ae hrW]
  change (∫ z,c z ∂p.val)+ε*(probabilityRelativeEntropy p.val P).toReal =
    (∫ x,f x ∂μ)+(∫ y,g y ∂ν)+(∫ z, ((((fun z => a z*c z) +
      fun z => ε*entropyConvex ((p.val.rnDeriv P z).toReal)) -
      fun z => a z*(f z.1+g z.2)) z)-ε*(1-b z) ∂P)
  rw [integral_sub ((hcA.add (iA.const_mul ε)).sub hsA) hiDiff,
    integral_sub' (hcA.add (iA.const_mul ε)) hsA,integral_add' hcA (iA.const_mul ε)]
  simp only [integral_const_mul,integral_sub (integrable_const (1:ℝ)) bi,integral_const,
    probReal_univ,one_smul]
  have hn : (∫ z,b z ∂P) = 1 := hOne
  rw [hn,sub_self,mul_zero,sub_zero]
  rw [integral_toReal_rnDeriv_mul hAc,hA,integral_toReal_rnDeriv_mul hAc,hS]
  ring

#print axioms entropyConvex_eq_zero_iff
#print axioms gibbs_finite_objective_exact
end Gibbs
section CellGeometry

variable {R : Ω → Ω → Prop} {μ ν : Measure Ω}

abbrev CellIndex (R : Ω → Ω → Prop) (μ ν : Measure Ω) := Option (SharedClass R μ ν)

def fullCell (i : CellIndex R μ ν) : Set Ω :=
  match i with
  | some i => sharedCell i
  | none => (⋃ i : SharedClass R μ ν, sharedCell i)ᶜ

theorem fullCell_measurable (h : Equivalence R)
    (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2}) [SFinite ν] (i : CellIndex R μ ν) :
    MeasurableSet (fullCell i) := by
  let := countable_shared_classes h hR μ ν
  cases i with
  | none => exact (MeasurableSet.iUnion (fun i => sharedCell_measurable hR i)).compl
  | some i => exact sharedCell_measurable hR i

theorem fullCell_code (h : Equivalence R) (i : CellIndex R μ ν) (x : Ω) :
    commonClassCode (R:=R) μ ν x = i ↔ x ∈ fullCell i := by
  cases i with
  | some i => exact commonClassCode_eq_some h μ ν x i
  | none =>
    rw [commonClassCode_eq_none]
    simp [fullCell]

theorem fullCell_union (h : Equivalence R) :
    (⋃ i : CellIndex R μ ν, fullCell i) = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨commonClassCode (R:=R) μ ν x,(fullCell_code h _ x).mp rfl⟩

theorem fullCell_disjoint (h : Equivalence R) :
    Pairwise (fun i j : CellIndex R μ ν => Disjoint (fullCell i) (fullCell j)) := by
  intro i j hij
  exact Set.disjoint_left.2 fun x hx hy => hij (((fullCell_code h i x).mpr hx).symm.trans
    ((fullCell_code h j x).mpr hy))

theorem sharedCell_masses (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] [SFinite ν] :
    Summable (fun i : SharedClass R μ ν => ρ.real (sharedCell i)) ∧
    (∑' i : SharedClass R μ ν,ρ.real (sharedCell i)) ≤ 1 := by
  let := countable_shared_classes h hR μ ν
  have hP : (∑' i : SharedClass R μ ν,ρ (sharedCell i)) = ρ (⋃ i : SharedClass R μ ν, sharedCell i) :=
    (measure_iUnion (sharedCell_pairwiseDisjoint h μ ν) (fun i => sharedCell_measurable hR i)).symm
  have hf : (∑' i : SharedClass R μ ν,ρ (sharedCell i)) ≠ ∞ := by
    rw [hP]
    exact measure_ne_top _ _
  refine ⟨ENNReal.summable_toReal hf,?_⟩
  change (∑' i : SharedClass R μ ν, (ρ (sharedCell i)).toReal) ≤ 1
  rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),hP,← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (by rw [← measure_univ (μ:=ρ)]; exact measure_mono (subset_univ _))

theorem fullCell_masses (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] [SFinite ν] :
    HasSum (fun i : CellIndex R μ ν => ρ.real (fullCell i)) 1 := by
  let := countable_shared_classes h hR μ ν
  have hP : (∑' i : CellIndex R μ ν,ρ (fullCell i)) = 1 := by
    rw [← measure_iUnion (fullCell_disjoint h) (fullCell_measurable h hR),fullCell_union h,measure_univ]
  have hF : (∑' i : CellIndex R μ ν,ρ (fullCell i)) ≠ ∞ := hP ▸ ENNReal.one_ne_top
  have hS := ENNReal.hasSum_toReal hF
  rwa [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),hP,ENNReal.toReal_one] at hS

theorem classCode_integral_eq_tsum (h : Equivalence R)
    (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2}) (ρ : Measure Ω) [SFinite ν]
    (u : CellIndex R μ ν → ℝ) (hi : Integrable (fun x => u (commonClassCode (R:=R) μ ν x)) ρ) :
    (∫ x,u (commonClassCode (R:=R) μ ν x) ∂ρ) =
      ∑' i, ρ.real (fullCell i)*u i := by
  let := countable_shared_classes h hR μ ν
  let : MeasurableSpace (CellIndex R μ ν) := ⊤
  let : MeasurableSingletonClass (CellIndex R μ ν) := ⟨fun i => by exact MeasurableSet.of_discrete⟩
  let a := commonClassCode (R:=R) μ ν
  have ma : Measurable a := commonClassCode_measurable h hR μ ν
  have mU : Measurable u := measurable_of_countable _
  have iu : Integrable u (ρ.map a) :=
    (integrable_map_measure mU.aestronglyMeasurable ma.aemeasurable).mpr hi
  rw [← integral_map ma.aemeasurable mU.aestronglyMeasurable,integral_countable iu]
  apply tsum_congr
  intro i
  have hA : a ⁻¹' {i} = fullCell i := by
    ext x
    exact fullCell_code h i x
  rw [Measure.real_def, Measure.map_apply ma (measurableSet_singleton _),hA]
  rfl

#print axioms sharedCell_masses
#print axioms fullCell_masses
#print axioms classCode_integral_eq_tsum
end CellGeometry
section Residual
variable {R : Ω → Ω → Prop} {μ ν : Measure Ω}

noncomputable def retainedRatio (p d : SharedClass R μ ν → ℝ) : CellIndex R μ ν → ℝ
  | none => 1
  | some i => (p i-d i)/p i

theorem retainedRatio_bounds (p d : SharedClass R μ ν → ℝ)
    (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 ≤ d i ∧ d i < p i) (i : CellIndex R μ ν) :
    0 < retainedRatio p d i ∧ retainedRatio p d i ≤ 1 := by
  cases i with
  | none => exact ⟨zero_lt_one,le_rfl⟩
  | some i =>
    exact ⟨div_pos (sub_pos.mpr (hd i).2) (hp i),
      (div_le_iff₀ (hp i)).mpr (by linarith [(hd i).1])⟩

theorem commonClassCode_composition_measurable (h : Equivalence R)
    (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2}) [SFinite ν]
    {E : Type*} [MeasurableSpace E] (u : CellIndex R μ ν → E) :
    Measurable (fun x => u (commonClassCode (R:=R) μ ν x)) := by
  let : MeasurableSpace (CellIndex R μ ν) := ⊤
  exact (Measurable.of_discrete (f:=u)).comp (commonClassCode_measurable h hR μ ν)

theorem retainedRatio_integral (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] [SFinite ν]
    (d : SharedClass R μ ν → ℝ)
    (hd : ∀ i, 0 ≤ d i ∧ d i < ρ.real (sharedCell i)) :
    (∫ x, retainedRatio (fun i => ρ.real (sharedCell i)) d (commonClassCode (R:=R) μ ν x) ∂ρ)
      = 1-(∑' i,d i) := by
  let p (i : SharedClass R μ ν) := ρ.real (sharedCell i)
  let u := retainedRatio p d
  let a := commonClassCode (R:=R) μ ν
  have hP (i : SharedClass R μ ν) : 0 < p i := (hd i).1.trans_lt (hd i).2
  have mub : Measurable (u ∘ a) := commonClassCode_composition_measurable h hR u
  have hI : Integrable (u ∘ a) ρ :=
    Integrable.of_bound mub.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      change ‖u (a x)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (retainedRatio_bounds p d hP hd (a x)).1.le]
      exact (retainedRatio_bounds p d hP hd (a x)).2)
  rw [classCode_integral_eq_tsum h hR ρ u hI]
  let D : CellIndex R μ ν → ℝ := fun i => i.elim 0 d
  have e (i : CellIndex R μ ν) : ρ.real (fullCell i)*u i = ρ.real (fullCell i)-D i := by
    cases i with
    | none => simp [u, retainedRatio,D]
    | some i =>
      change p i*((p i-d i)/p i)=p i-d i
      field_simp [(hP i).ne']
  have sD : Summable d := (sharedCell_masses (μ:=μ) (ν:=ν) h hR ρ).1.of_nonneg_of_le
    (fun i => (hd i).1) (fun i => (hd i).2.le)
  have hSum := fullCell_masses (μ:=μ) (ν:=ν) h hR ρ
  have hOpt : HasSum D (∑' i,d i) := by
    apply (show Function.Injective (some : SharedClass R μ ν → CellIndex R μ ν) from Option.some_injective _).hasSum_iff ?_ |>.mp
    · exact sD.hasSum
    · intro j hj
      cases j with
      | none => rfl
      | some i => exact (hj ⟨i,rfl⟩).elim
  simp_rw [e]
  rw [hSum.summable.tsum_sub hOpt.summable,hSum.tsum_eq,hOpt.tsum_eq]

theorem retainedRatio_restricted_integral (h : Equivalence R)
    (ρ : Measure Ω) (d : SharedClass R μ ν → ℝ) (i : SharedClass R μ ν)
    (hp : 0 < ρ.real (sharedCell i)) (hmeas : MeasurableSet (sharedCell i)) :
    (∫ x in sharedCell i, retainedRatio (fun i => ρ.real (sharedCell i)) d
      (commonClassCode (R:=R) μ ν x) ∂ρ) = ρ.real (sharedCell i)-d i := by
  rw [setIntegral_congr_fun hmeas (g:=fun _ => (ρ.real (sharedCell i)-d i)/ρ.real (sharedCell i))
    (fun x hx => by rw [(commonClassCode_eq_some h μ ν x i).mpr hx]; rfl),
    setIntegral_const,smul_eq_mul]
  field_simp [hp.ne']

#print axioms retainedRatio_integral
#print axioms retainedRatio_restricted_integral
end Residual
section Candidate
variable {R : Ω → Ω → Prop} {μ ν : Measure Ω}

theorem mem_positiveClassBand_iff (h : Equivalence R) (z : Ω×Ω) :
    z ∈ positiveClassBand (R:=R) μ ν ↔
      ∃ i : SharedClass R μ ν, commonClassCode (R:=R) μ ν z.1 = some i ∧
        commonClassCode (R:=R) μ ν z.2 = some i := by
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact ⟨i,(commonClassCode_eq_some h μ ν z.1 i).mpr hi.1,
      (commonClassCode_eq_some h μ ν z.2 i).mpr hi.2⟩
  · rintro ⟨i,hx,hy⟩
    exact mem_iUnion.mpr ⟨i,(commonClassCode_eq_some h μ ν z.1 i).mp hx,
      (commonClassCode_eq_some h μ ν z.2 i).mp hy⟩

theorem positiveClassBand_symm (h : Equivalence R) (z : Ω×Ω) :
    z.swap ∈ positiveClassBand (R:=R) μ ν ↔ z ∈ positiveClassBand (R:=R) μ ν := by
  simp only [mem_positiveClassBand_iff h,Prod.fst_swap,Prod.snd_swap, and_comm]

noncomputable def mainDensity (k t : ℝ) (p q d : SharedClass R μ ν → ℝ) (z : Ω×Ω) : ℝ :=
  retainedRatio p d (commonClassCode (R:=R) μ ν z.1) *
      retainedRatio q d (commonClassCode (R:=R) μ ν z.2) / t *
    (if z ∈ positiveClassBand (R:=R) μ ν then 1+k else 1)

private theorem density_gibbs_rows
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2}) [SFinite ν]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (k t : ℝ) (ht : 0 < t)
    (p d : SharedClass R μ ν → ℝ)
    (q : SharedClass R μ ν → ℝ) (hq : ∀ i, q i = ρ.real (sharedCell i))
    (hp : ∀ i, 0 < p i) (hqP : ∀ i, 0 < q i)
    (_hpd : ∀ i, 0 ≤ d i ∧ d i < p i) (hqd : ∀ i, 0 ≤ d i ∧ d i < q i)
    (hEq : ∀ i, t*d i=k*(p i-d i)*(q i-d i)) (hSum : t+(∑' i,d i)=1) :
    ∀ x, ∫ y,mainDensity (R:=R) k t p q d (x,y) ∂ρ = 1 := by
  let a := commonClassCode (R:=R) μ ν
  let u := retainedRatio p d
  let v (y : Ω) := retainedRatio q d (a y)
  have vm : Measurable v := commonClassCode_composition_measurable h hR _
  have vi : Integrable v ρ := Integrable.of_bound vm.aestronglyMeasurable 1 (Eventually.of_forall fun y => by
    have H := retainedRatio_bounds q d hqP hqd (a y)
    change ‖retainedRatio q d (a y)‖ ≤ 1
    simpa [Real.norm_eq_abs,abs_of_nonneg H.1.le] using H.2)
  have vI : (∫ y,v y ∂ρ) = t := by
    have e : q = fun i => ρ.real (sharedCell i) := funext hq
    have H := retainedRatio_integral (μ:=μ) (ν:=ν) h hR ρ d (fun i => hq i ▸ hqd i)
    dsimp only [v,a]
    rw [e,H]
    linarith
  intro x
  by_cases hN : a x = none
  · have hD (y : Ω) : mainDensity (R:=R) k t p q d (x,y) = (1/t)*v y := by
      have hx : (x,y) ∉ positiveClassBand (R:=R) μ ν := by
        intro hx
        obtain ⟨i,hi,_⟩ := (mem_positiveClassBand_iff h (x,y)).mp hx
        have hj : a x = some i := hi
        rw [hN] at hj
        cases hj
      unfold mainDensity
      dsimp only [Prod.fst,Prod.snd]
      change u (a x)*v y/t*(if (x,y) ∈ positiveClassBand (R:=R) μ ν then 1+k else 1) = _
      rw [hN,ite_eq_right hx]
      dsimp [u,retainedRatio]
      ring
    simp_rw [hD,integral_const_mul,vI]
    field_simp [ht.ne']
  · obtain ⟨i,hi⟩ : ∃ i, a x = some i := by
      cases hx : a x with
      | none => exact (hN hx).elim
      | some i => exact ⟨i,rfl⟩
    let C := sharedCell i
    have cm : MeasurableSet C := sharedCell_measurable hR i
    have hy (y : Ω) : (x,y) ∈ positiveClassBand (R:=R) μ ν ↔ y ∈ C := by
      rw [mem_positiveClassBand_iff h]
      constructor
      · rintro ⟨j,hx,hy⟩
        have hJ : a x = some j := hx
        rw [hi] at hJ
        have hIj := Option.some.inj hJ
        exact (commonClassCode_eq_some h μ ν y i).mp (hIj.symm ▸ hy)
      · exact fun hy => ⟨i,hi,(commonClassCode_eq_some h μ ν y i).mpr hy⟩
    have hD (y : Ω) : mainDensity (R:=R) k t p q d (x,y) =
        (u (a x)/t)*(v y+k*C.indicator v y) := by
      change u (a x)*v y/t*(if (x,y) ∈ positiveClassBand (R:=R) μ ν then 1+k else 1) = _
      rw [hy]
      by_cases hmem : y ∈ C <;> simp [Set.indicator_of_mem,Set.indicator_of_notMem,hmem] <;> ring
    have vC : (∫ y in C,v y ∂ρ) = q i-d i := by
      have e : q = fun i => ρ.real (sharedCell i) := funext hq
      dsimp only [C,v,a]
      rw [e]
      exact retainedRatio_restricted_integral h ρ d i (hq i ▸ hqP i) cm
    simp_rw [hD,integral_const_mul]
    rw [integral_add vi ((vi.indicator cm).const_mul k),integral_const_mul,integral_indicator cm,vI,vC,hi]
    change ((p i-d i)/p i/t)*(t+k*(q i-d i)) = 1
    field_simp [(hp i).ne',ht.ne']
    nlinarith [hEq i]

private theorem density_gibbs_columns
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2}) [SFinite ν]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (k t : ℝ) (ht : 0 < t)
    (p : SharedClass R μ ν → ℝ) (hp : ∀ i, p i = ρ.real (sharedCell i))
    (q d : SharedClass R μ ν → ℝ) (hpP : ∀ i, 0 < p i) (hqP : ∀ i, 0 < q i)
    (hpd : ∀ i, 0 ≤ d i ∧ d i < p i) (hqd : ∀ i, 0 ≤ d i ∧ d i < q i)
    (hEq : ∀ i, t*d i=k*(p i-d i)*(q i-d i)) (hSum : t+(∑' i,d i)=1) :
    ∀ y, ∫ x,mainDensity (R:=R) k t p q d (x,y) ∂ρ = 1 := by
  intro y
  have hEq' (i : SharedClass R μ ν) : t*d i=k*(q i-d i)*(p i-d i) := by rw [hEq i]; ring
  rw [← density_gibbs_rows h hR ρ k t ht q d p hp hqP hpP hqd hpd hEq' hSum y]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp [mainDensity]
    rw [show ((x,y) ∈ positiveClassBand (R:=R) μ ν) ↔ ((y,x) ∈ positiveClassBand (R:=R) μ ν)
      from (positiveClassBand_symm h (x,y)).symm]
    rw [mul_comm (retainedRatio p d _) _]

#print axioms density_gibbs_rows
#print axioms density_gibbs_columns
end Candidate
section Law
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem withDensity_of_both_fibre_integrals_one
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (b : A×B → ℝ≥0∞) (mb : Measurable b)
    (hX : ∀ x, ∫⁻ y, b (x,y) ∂ν = 1) (hY : ∀ y, ∫⁻ x,b (x,y) ∂μ = 1) :
    ((μ.prod ν).withDensity b).fst = μ ∧ ((μ.prod ν).withDensity b).snd = ν := by
  constructor
  · ext S hS
    rw [Measure.fst_apply hS,withDensity_apply _ (measurable_fst hS),
      ← lintegral_indicator (measurable_fst hS),lintegral_prod _
        (mb.indicator (measurable_fst hS)).aemeasurable]
    have h (x : A) : (∫⁻ y,(Prod.fst ⁻¹' S).indicator b (x,y) ∂ν)=
        S.indicator (fun _ => (1:ℝ≥0∞)) x := by
      by_cases hx : x ∈ S
      · have E (y : B) : (Prod.fst ⁻¹' S).indicator b (x,y)=b (x,y) := indicator_of_mem (show (x,y) ∈ Prod.fst ⁻¹' S from hx) _
        simp only [E,hX,indicator_of_mem hx]
      · have E (y : B) : (Prod.fst ⁻¹' S).indicator b (x,y)=0 := indicator_of_notMem (show (x,y) ∉ Prod.fst ⁻¹' S from hx) _
        simp only [E,lintegral_zero,indicator_of_notMem hx]
    simp [h,lintegral_indicator hS]
  · ext S hS
    rw [Measure.snd_apply hS,withDensity_apply _ (measurable_snd hS),
      ← lintegral_indicator (measurable_snd hS),lintegral_prod_symm _
        (mb.indicator (measurable_snd hS)).aemeasurable]
    have h (y : B) : (∫⁻ x,(Prod.snd ⁻¹' S).indicator b (x,y) ∂μ)=
        S.indicator (fun _ => (1:ℝ≥0∞)) y := by
      by_cases hy : y ∈ S
      · have E (x : A) : (Prod.snd ⁻¹' S).indicator b (x,y)=b (x,y) := indicator_of_mem (show (x,y) ∈ Prod.snd ⁻¹' S from hy) _
        simp only [E,hY,indicator_of_mem hy]
      · have E (x : A) : (Prod.snd ⁻¹' S).indicator b (x,y)=0 := indicator_of_notMem (show (x,y) ∉ Prod.snd ⁻¹' S from hy) _
        simp only [E,lintegral_zero,indicator_of_notMem hy]
    simp [h,lintegral_indicator hS]

#print axioms withDensity_of_both_fibre_integrals_one
end Law

section ActualGibbs
variable {R : Ω → Ω → Prop} {μ ν : Measure Ω}

theorem mainDensity_measurable
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2}) [SFinite ν]
    (k t : ℝ) (p q d : SharedClass R μ ν → ℝ) :
    Measurable (mainDensity (R:=R) k t p q d) := by
  have hm := positiveClassBand_measurable h hR μ ν
  have hm1 := commonClassCode_composition_measurable h hR (retainedRatio p d)
  have hm2 := commonClassCode_composition_measurable h hR (retainedRatio q d)
  exact (((hm1.comp measurable_fst).mul (hm2.comp measurable_snd)).div_const _).mul
    (Measurable.ite hm measurable_const measurable_const)

theorem mainDensity_bounded
    (k t : ℝ) (hk : 0 ≤ k) (ht : 0 < t) (p q d : SharedClass R μ ν → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hpd : ∀ i, 0 ≤ d i ∧ d i < p i) (hqd : ∀ i, 0 ≤ d i ∧ d i < q i) :
    ∀ z, 0 < mainDensity (R:=R) k t p q d z ∧ mainDensity (R:=R) k t p q d z ≤ (1+k)/t := by
  intro z
  obtain ⟨u0,u1⟩ := retainedRatio_bounds p d hp hpd (commonClassCode (R:=R) μ ν z.1)
  obtain ⟨v0,v1⟩ := retainedRatio_bounds q d hq hqd (commonClassCode (R:=R) μ ν z.2)
  have H : 0 < retainedRatio p d (commonClassCode (R:=R) μ ν z.1) *
      retainedRatio q d (commonClassCode (R:=R) μ ν z.2) :=
    mul_pos u0 v0
  have H1 : retainedRatio p d (commonClassCode (R:=R) μ ν z.1) *
      retainedRatio q d (commonClassCode (R:=R) μ ν z.2) ≤ 1 := by
    simpa only [mul_one] using mul_le_mul u1 v1 v0.le zero_le_one
  unfold mainDensity
  split_ifs
  · exact ⟨mul_pos (div_pos H ht) (by positivity), by
      rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right ht]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right H1 (by positivity : 0 ≤ 1+k)⟩
  · rw [mul_one,div_le_div_iff_of_pos_right ht]
    exact ⟨div_pos H ht,H1.trans (by linarith)⟩

theorem scalar_balanced_density_is_physical
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k t : ℝ) (hk : 0 ≤ k) (ht : 0 < t)
    (p q d : SharedClass R μ ν → ℝ)
    (hp : ∀ i, p i = μ.real (sharedCell i)) (hq : ∀ i, q i = ν.real (sharedCell i))
    (hpP : ∀ i, 0 < p i) (hqP : ∀ i, 0 < q i)
    (hpd : ∀ i, 0 ≤ d i ∧ d i < p i) (hqd : ∀ i, 0 ≤ d i ∧ d i < q i)
    (hEq : ∀ i, t*d i=k*(p i-d i)*(q i-d i)) (hSum : t+(∑' i,d i)=1) :
    let b := mainDensity (R:=R) k t p q d
    let ρ := (μ.prod ν).withDensity (fun z => ENNReal.ofReal (b z))
    ρ.fst = μ ∧ ρ.snd = ν ∧ (∫ z,b z ∂μ.prod ν)=1 := by
  let b := mainDensity (R:=R) k t p q d
  have bm : Measurable b := mainDensity_measurable h hR k t p q d
  have bB := mainDensity_bounded k t hk ht p q d hpP hqP hpd hqd
  have hiX (x : Ω) : Integrable (fun y => b (x,y)) ν := Integrable.of_bound
    (bm.comp measurable_prodMk_left).aestronglyMeasurable ((1+k)/t)
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (bB (x,y)).1.le]; exact (bB (x,y)).2)
  have hiY (y : Ω) : Integrable (fun x => b (x,y)) μ := Integrable.of_bound
    (bm.comp measurable_prodMk_right).aestronglyMeasurable ((1+k)/t)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (bB (x,y)).1.le]; exact (bB (x,y)).2)
  have hhX : ∀ x, (∫ y,b (x,y) ∂ν) = 1 := density_gibbs_rows h hR ν k t ht p d q hq hpP hqP hpd hqd hEq hSum
  have hhY : ∀ y, (∫ x,b (x,y) ∂μ) = 1 := density_gibbs_columns h hR μ k t ht p hp q d hpP hqP hpd hqd hEq hSum
  obtain ⟨gX,gY⟩ := withDensity_of_both_fibre_integrals_one μ ν
    (fun z => ENNReal.ofReal (b z)) bm.ennreal_ofReal
    (fun x => by rw [← ofReal_integral_eq_lintegral_ofReal (hiX x) (Eventually.of_forall fun y => (bB (x,y)).1.le),
      hhX x,ENNReal.ofReal_one])
    (fun y => by rw [← ofReal_integral_eq_lintegral_ofReal (hiY y) (Eventually.of_forall fun x => (bB (x,y)).1.le),
      hhY y,ENNReal.ofReal_one])
  have bi : Integrable b (μ.prod ν) := Integrable.of_bound bm.aestronglyMeasurable ((1+k)/t)
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (bB z).1.le]; exact (bB z).2)
  exact ⟨gX,gY,by rw [integral_prod b bi]; simp [hhX]⟩

#print axioms scalar_balanced_density_is_physical
end ActualGibbs
section OptimalGibbs
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

noncomputable def gibbsEnergy {μ : Measure A} {ν : Measure B} (c : A×B → ℝ) (ε : ℝ)
    (p : EntropyCouplings μ ν) : ℝ≥0∞ :=
  (∫⁻ z,ENNReal.ofReal (c z) ∂p.val)+ENNReal.ofReal ε*probabilityRelativeEntropy p.val (μ.prod ν)

private theorem gibbsEnergy_toReal_of_cost
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ]
    (p : EntropyCouplings μ ν) (c : A×B → ℝ) (mc : Measurable c) (W : ℝ)
    (hc : ∀ z, 0 ≤ c z ∧ c z ≤ W) (ε : ℝ) (hε : 0 ≤ ε)
    (hH : probabilityRelativeEntropy p.val (μ.prod ν) ≠ ∞) :
    gibbsEnergy c ε p ≠ ∞ ∧
      (gibbsEnergy c ε p).toReal = (∫ z,c z ∂p.val)+ε*(probabilityRelativeEntropy p.val (μ.prod ν)).toReal := by
  have hP : IsProbabilityMeasure p.val := ⟨by rw [← Measure.fst_univ,p.2.1,measure_univ]⟩
  have iC : Integrable c p.val := Integrable.of_bound mc.aestronglyMeasurable W
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hc z).1]; exact (hc z).2)
  unfold gibbsEnergy
  rw [← ofReal_integral_eq_lintegral_ofReal iC (Eventually.of_forall fun z => (hc z).1)]
  have hProd : ENNReal.ofReal ε*probabilityRelativeEntropy p.val (μ.prod ν) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH
  exact ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hProd⟩,by
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hProd,ENNReal.toReal_mul,ENNReal.toReal_ofReal hε,
      ENNReal.toReal_ofReal (integral_nonneg fun z => (hc z).1)]⟩

theorem physical_Gibbs_certifies_unique_minimum
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (q : EntropyCouplings μ ν) (c : A×B → ℝ) (mc : Measurable c) (W : ℝ)
    (hc : ∀ z, 0 ≤ c z ∧ c z ≤ W)
    (f : A → ℝ) (g : B → ℝ) (fi : Integrable f μ) (gi : Integrable g ν)
    (ε : ℝ) (hε : 0 < ε)
    (b : A×B → ℝ) (mb : Measurable b) (Bmax : ℝ) (hb : ∀ z, 0 < b z ∧ b z ≤ Bmax)
    (hG : ∀ᵐ z ∂μ.prod ν, f z.1+g z.2=c z+ε*Real.log (b z))
    (hOne : (∫ z,b z ∂μ.prod ν)=1)
    (hQ : q.val = (μ.prod ν).withDensity (fun z => ENNReal.ofReal (b z))) :
    gibbsEnergy c ε q ≠ ∞ ∧
    (gibbsEnergy c ε q).toReal = (∫ x,f x ∂μ)+(∫ y,g y ∂ν) ∧
    ∀ p : EntropyCouplings μ ν, gibbsEnergy c ε q ≤ gibbsEnergy c ε p ∧
      (gibbsEnergy c ε p = gibbsEnergy c ε q ↔ p=q) := by
  let P := μ.prod ν
  have qP : IsProbabilityMeasure q.val := ⟨by rw [← Measure.fst_univ,q.2.1,measure_univ]⟩
  have hQac : q.val ≪ P := hQ ▸ withDensity_absolutelyContinuous _ _
  have hQd : (fun z => (q.val.rnDeriv P z).toReal) =ᵐ[P] b := by
    rw [hQ]
    exact (Measure.rnDeriv_withDensity P mb.ennreal_ofReal).mono fun z hz => by
      change ((P.withDensity fun z => ENNReal.ofReal (b z)).rnDeriv P z).toReal = b z
      rw [hz,ENNReal.toReal_ofReal (hb z).1.le]
  have hQdom : q.val ≤ ENNReal.ofReal Bmax • P := by
    rw [hQ,← withDensity_const]
    exact withDensity_mono (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal (hb z).2)
  have hQT := bounded_density_relative_entropy_finite q.val P (ENNReal.ofReal Bmax) ENNReal.ofReal_ne_top hQdom
  obtain ⟨hqF,hqR⟩ := gibbsEnergy_toReal_of_cost q c mc W hc ε hε.le hQT
  obtain ⟨_,hF,_,hF0⟩ := gibbs_finite_objective_exact μ ν q c mc W hc f g fi gi ε hε
    b mb Bmax hb hG hOne hQac hQT
  have hR : (gibbsEnergy c ε q).toReal = (∫ x,f x ∂μ)+(∫ y,g y ∂ν) := by
    rw [hqR,hF,hF0.mpr hQd,add_zero]
  refine ⟨hqF,hR,?_⟩
  intro p
  by_cases hInf : gibbsEnergy c ε p = ∞
  · rw [hInf]
    exact ⟨le_top,⟨fun hq => (hqF hq.symm).elim,fun hp => (hqF (hp ▸ hInf)).elim⟩⟩
  have hPT : probabilityRelativeEntropy p.val P ≠ ∞ := by
    have h := (ENNReal.add_ne_top.mp hInf).2
    intro ht
    apply h
    rw [ht,ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hε))]
  have pP : IsProbabilityMeasure p.val := ⟨by rw [← Measure.fst_univ,p.2.1,measure_univ]⟩
  have hPac : p.val ≪ P := relative_entropy_ne_top_implies_ac _ _ hPT
  obtain ⟨_,hpR⟩ := gibbsEnergy_toReal_of_cost p c mc W hc ε hε.le hPT
  obtain ⟨_,hPcost,hDiff,hZero⟩ := gibbs_finite_objective_exact μ ν p c mc W hc f g fi gi ε hε
    b mb Bmax hb hG hOne hPac hPT
  refine ⟨(ENNReal.toReal_le_toReal hqF hInf).mp ?_,?_⟩
  · rw [hR,hpR,hPcost]
    exact le_add_of_nonneg_right hDiff
  · constructor
    · intro h
      have HR := congrArg ENNReal.toReal h
      rw [hpR,hR,hPcost] at HR
      have hD := hZero.mp (by linarith [HR])
      apply Subtype.ext
      rw [hQ,← Measure.withDensity_rnDeriv_eq _ _ hPac]
      exact withDensity_congr_ae
        (by filter_upwards [hD,Measure.rnDeriv_lt_top p.val P] with z hz hzt
            rw [← hz,ENNReal.ofReal_toReal hzt.ne])
    · rintro rfl
      rfl

#print axioms physical_Gibbs_certifies_unique_minimum
end OptimalGibbs
section ActualPotentials
variable {R : Ω → Ω → Prop} {μ ν : Measure Ω}

noncomputable def equivalenceCost (R : Ω → Ω → Prop) (z : Ω×Ω) : ℝ :=
  if R z.1 z.2 then 0 else 1

theorem equivalenceCost_measurable {R : Ω → Ω → Prop}
    (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2}) : Measurable (equivalenceCost R) :=
  Measurable.ite hR measurable_const measurable_const

omit [MeasurableSpace Ω] in
theorem equivalenceCost_bounds (R : Ω → Ω → Prop) (z : Ω×Ω) :
    0 ≤ equivalenceCost R z ∧ equivalenceCost R z ≤ 1 := by unfold equivalenceCost; split <;> norm_num

private theorem retainedRatio_from_row_one_lower
    (k t : ℝ) (hk : 0 ≤ k) (ht : 0 < t) (p q d : SharedClass R μ ν → ℝ)
    (hqP : ∀ i, 0 < q i) (hqd : ∀ i, 0 ≤ d i ∧ d i < q i)
    (hpP : ∀ i, 0 < p i) (hpd : ∀ i, 0 ≤ d i ∧ d i < p i)
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2}) [SFinite ν]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (hr : ∀ x, (∫ y,mainDensity (R:=R) k t p q d (x,y) ∂ρ)=1) :
    ∀ x, t/(1+k) ≤ retainedRatio p d (commonClassCode (R:=R) μ ν x) := by
  intro x
  let u := retainedRatio p d (commonClassCode (R:=R) μ ν x)
  have hU : 0 < u := (retainedRatio_bounds p d hpP hpd _).1
  let Bmax := (1+k)/t
  have bB := mainDensity_bounded k t hk ht p q d hpP hqP hpd hqd
  have bm := mainDensity_measurable h hR k t p q d
  have hi (x : Ω) : Integrable (fun y => mainDensity (R:=R) k t p q d (x,y)) ρ :=
    Integrable.of_bound (bm.comp measurable_prodMk_left).aestronglyMeasurable Bmax
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (bB (x,y)).1.le]; exact (bB (x,y)).2)
  have hpt (y : Ω) : mainDensity (R:=R) k t p q d (x,y) ≤ u*(1+k)/t := by
    let v := retainedRatio q d (commonClassCode (R:=R) μ ν y)
    have hv := retainedRatio_bounds q d hqP hqd (commonClassCode (R:=R) μ ν y)
    have hUV : u*v ≤ u := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv.2 hU.le
    have hUV0 : 0 ≤ u*v/t := div_nonneg (mul_nonneg hU.le hv.1.le) ht.le
    unfold mainDensity
    change u*v/t*(if (x,y)∈ positiveClassBand (R:=R) μ ν then 1+k else 1) ≤ _
    rw [div_mul_eq_mul_div]
    split_ifs
    · exact (div_le_div_iff_of_pos_right ht).mpr (mul_le_mul_of_nonneg_right hUV (by positivity))
    · exact (div_le_div_iff_of_pos_right ht).mpr (by rw [mul_one]; linarith [mul_nonneg hU.le hk])
  have hle := integral_mono (hi x) (integrable_const (u*(1+k)/t)) hpt
  rw [hr x,integral_const,probReal_univ,one_smul] at hle
  change t/(1+k) ≤ u
  apply (div_le_iff₀ (by positivity : 0 < 1+k)).mpr
  exact one_mul t ▸ (le_div_iff₀ ht).mp hle

theorem balanced_equivalence_potentials
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ε t : ℝ) (he : 0 < ε) (ht : 0 < t)
    (p q d : SharedClass R μ ν → ℝ)
    (hp : ∀ i, p i = μ.real (sharedCell i)) (hq : ∀ i, q i = ν.real (sharedCell i))
    (hpP : ∀ i, 0 < p i) (hqP : ∀ i, 0 < q i)
    (hpd : ∀ i, 0 ≤ d i ∧ d i < p i) (hqd : ∀ i, 0 ≤ d i ∧ d i < q i)
    (hEq : ∀ i, t*d i=(Real.exp (1/ε)-1)*(p i-d i)*(q i-d i)) (hSum : t+(∑' i,d i)=1) :
    let b := mainDensity (R:=R) (Real.exp (1/ε)-1) t p q d
    ∃ (f g : Ω → ℝ), Measurable f ∧ Measurable g ∧
      (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C ∧ ‖g x‖ ≤ C) ∧
      (∀ ⦃x y⦄, R x y → f x=f y ∧ g x=g y) ∧
      ∀ᵐ z ∂μ.prod ν, f z.1+g z.2=equivalenceCost R z+ε*Real.log (b z) := by
  let k := Real.exp (1/ε)-1
  have hk : 0 ≤ k := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (div_nonneg zero_le_one he.le))
  let a := commonClassCode (R:=R) μ ν
  let u (x : Ω) := retainedRatio p d (a x)
  let v (x : Ω) := retainedRatio q d (a x)
  let f (x : Ω) := ε*Real.log (u x)
  let g (x : Ω) := 1+ε*(Real.log (v x)-Real.log t)
  have bRows := density_gibbs_rows h hR ν k t ht p d q hq hpP hqP hpd hqd hEq hSum
  have bSim (i : SharedClass R μ ν) : t*d i=k*(q i-d i)*(p i-d i) := by rw [hEq i]; ring
  have bRows' := density_gibbs_rows h hR μ k t ht q d p hp hqP hpP hqd hpd bSim hSum
  have bU := retainedRatio_from_row_one_lower k t hk ht p q d hqP hqd hpP hpd h hR ν bRows
  have bV := retainedRatio_from_row_one_lower k t hk ht q p d hpP hpd hqP hqd h hR μ bRows'
  have uB (x : Ω) : 0 < u x ∧ u x ≤ 1 := retainedRatio_bounds p d hpP hpd (a x)
  have vB (x : Ω) : 0 < v x ∧ v x ≤ 1 := retainedRatio_bounds q d hqP hqd (a x)
  have um : Measurable u := commonClassCode_composition_measurable h hR _
  have vm : Measurable v := commonClassCode_composition_measurable h hR _
  have mf : Measurable f := (Real.measurable_log.comp um).const_mul _
  have mg : Measurable g := measurable_const.add (((Real.measurable_log.comp vm).sub measurable_const).const_mul _)
  have logBound {v' : ℝ} (hLo : t/(1+k) ≤ v') (hUp : v' ≤ 1) : |Real.log v'| ≤ |Real.log (t/(1+k))| := by
    have hL : 0 < t/(1+k) := by positivity
    have hLt := Real.log_le_log hL hLo
    have hLe := Real.log_nonpos (hL.le.trans hLo) hUp
    have hb := Real.log_nonpos hL.le (hLo.trans hUp)
    rwa [abs_of_nonpos hLe,abs_of_nonpos hb,neg_le_neg_iff] 
  let C := 1+ε*(|Real.log (t/(1+k))|+|Real.log t|)
  refine ⟨f,g,mf,mg,⟨C,?_⟩,?_,?_⟩
  · intro x
    have hFx : ‖f x‖ ≤ ε*|Real.log (t/(1+k))| := by
      dsimp [f]
      rw [abs_mul,abs_of_nonneg he.le]
      exact mul_le_mul_of_nonneg_left (logBound (bU x) (uB x).2) he.le
    have hGx : ‖g x‖ ≤ C := by
      dsimp [g,C]
      apply (abs_add_le _ _).trans
      rw [abs_one,abs_mul,abs_of_nonneg he.le]
      exact add_le_add_right (mul_le_mul_of_nonneg_left ((abs_sub (Real.log (v x)) (Real.log t)).trans
        (add_le_add_left (logBound (bV x) (vB x).2) (|Real.log t|))) he.le) 1
    exact ⟨hFx.trans (by dsimp [C]; nlinarith [abs_nonneg (Real.log t)]),hGx⟩
  · intro x y hxy
    have hu : u x = u y := congrArg (retainedRatio p d) (commonClassCode_invariant h μ ν hxy)
    have hv : v x = v y := congrArg (retainedRatio q d) (commonClassCode_invariant h μ ν hxy)
    exact ⟨congrArg (fun z => ε*Real.log z) hu,congrArg (fun z => 1+ε*(Real.log z-Real.log t)) hv⟩
  · filter_upwards [equivalence_ae_positive_class_band h hR μ ν] with z hz
    have hu := (uB z.1).1
    have hv := (vB z.2).1
    have hB : (u z.1*v z.2/t) ≠ 0 := div_ne_zero (mul_ne_zero hu.ne' hv.ne') ht.ne'
    change ε*Real.log (u z.1)+(1+ε*(Real.log (v z.2)-Real.log t)) =
      equivalenceCost R z+ε*Real.log ((u z.1*v z.2/t)*
        (if z∈ positiveClassBand (R:=R) μ ν then 1+k else 1))
    unfold equivalenceCost
    by_cases hRz : R z.1 z.2
    · rw [ite_eq_left hRz,ite_eq_left (hz.mp hRz),Real.log_mul hB (by positivity),Real.log_div
        (mul_ne_zero hu.ne' hv.ne') ht.ne',Real.log_mul hu.ne' hv.ne']
      have hm : 1+k=Real.exp (1/ε) := by dsimp [k]; ring
      rw [hm,Real.log_exp]
      field_simp [he.ne']
      ring
    · rw [ite_eq_right hRz,ite_eq_right (mt hz.mpr hRz),mul_one,
        Real.log_div (mul_ne_zero hu.ne' hv.ne') ht.ne',Real.log_mul hu.ne' hv.ne']
      ring

#print axioms balanced_equivalence_potentials
end ActualPotentials
section SemiDual
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

noncomputable def columnPartition (μ : Measure A) (c : A×B → ℝ) (ε : ℝ) (f : A → ℝ) (y : B) : ℝ :=
  ∫ x,Real.exp ((f x-c (x,y))/ε) ∂μ

noncomputable def columnPotential (μ : Measure A) (c : A×B → ℝ) (ε : ℝ) (f : A → ℝ) (y : B) : ℝ :=
  -ε*Real.log (columnPartition μ c ε f y)

noncomputable def columnGibbsDensity (μ : Measure A) (c : A×B → ℝ) (ε : ℝ) (f : A → ℝ) (z : A×B) : ℝ :=
  Real.exp ((f z.1-c z)/ε)/columnPartition μ c ε f z.2

theorem columnGibbs_probability_certificate
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : A×B → ℝ) (mc : Measurable c) (W : ℝ) (hc : ∀ z, 0 ≤ c z ∧ c z ≤ W)
    (ε : ℝ) (he : 0 < ε) (f : A → ℝ) (mf : Measurable f) (K : ℝ) (hK : ∀ x, ‖f x‖ ≤ K) :
    let g := columnPotential μ c ε f
    let b := columnGibbsDensity μ c ε f
    Measurable g ∧ Integrable g ν ∧ Measurable b ∧
    (∃ C : ℝ, ∀ z, 0 < b z ∧ b z ≤ C) ∧ (∫ z,b z ∂μ.prod ν)=1 ∧
    ∀ z, f z.1+g z.2=c z+ε*Real.log (b z) := by
  let a (z : A×B) := Real.exp ((f z.1-c z)/ε)
  let Z := columnPartition μ c ε f
  let g := columnPotential μ c ε f
  let b := columnGibbsDensity μ c ε f
  let L := Real.exp ((-K-W)/ε)
  let U := Real.exp (K/ε)
  have ma : Measurable a := Real.measurable_exp.comp (((mf.comp measurable_fst).sub mc).div_const ε)
  have am (z : A×B) : L ≤ a z ∧ a z ≤ U := by
    have hk := hK z.1
    rw [Real.norm_eq_abs,abs_le] at hk
    change Real.exp ((-K-W)/ε) ≤ Real.exp ((f z.1-c z)/ε) ∧
      Real.exp ((f z.1-c z)/ε) ≤ Real.exp (K/ε)
    exact ⟨Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [(hc z).2]) he.le),
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [(hc z).1]) he.le)⟩
  have hL : 0 < L := Real.exp_pos _
  have hU : 0 < U := Real.exp_pos _
  have ai (y : B) : Integrable (fun x => a (x,y)) μ := Integrable.of_bound
    (ma.comp measurable_prodMk_right).aestronglyMeasurable U
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hL.le.trans (am (x,y)).1)]; exact (am (x,y)).2)
  have hmZ : Measurable Z := (ma.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hZ (y : B) : L ≤ Z y ∧ Z y ≤ U := by
    have n1 := integral_mono (integrable_const L) (ai y) (fun x => (am (x,y)).1)
    have n2 := integral_mono (ai y) (integrable_const U) (fun x => (am (x,y)).2)
    rw [integral_const,probReal_univ,one_smul] at n1 n2
    exact ⟨n1,n2⟩
  have mg : Measurable g := (Real.measurable_log.comp hmZ).const_mul _
  have gI : Integrable g ν := by
    refine Integrable.of_bound mg.aestronglyMeasurable (ε*(|Real.log L|+|Real.log U|))
      (Eventually.of_forall fun y => ?_)
    have hl := Real.log_le_log hL (hZ y).1
    have hu := Real.log_le_log (hL.trans_le (hZ y).1) (hZ y).2
    have ha : |Real.log (Z y)| ≤ |Real.log L|+|Real.log U| :=
      abs_le.mpr ⟨by linarith [neg_abs_le (Real.log L),abs_nonneg (Real.log U)],
        by linarith [le_abs_self (Real.log U),abs_nonneg (Real.log L)]⟩
    change |(-ε)*Real.log (Z y)| ≤ _
    rw [abs_mul,abs_neg,abs_of_nonneg he.le]
    exact mul_le_mul_of_nonneg_left ha he.le
  have mb : Measurable b := ma.div (hmZ.comp measurable_snd)
  have hb (z : A×B) : 0 < b z ∧ b z ≤ U/L := by
    change 0 < a z/Z z.2 ∧ a z/Z z.2 ≤ U/L
    exact ⟨div_pos (hL.trans_le (am z).1) (hL.trans_le (hZ z.2).1),
      div_le_div₀ hU.le (am z).2 hL (hZ z.2).1⟩
  have bi : Integrable b (μ.prod ν) := Integrable.of_bound mb.aestronglyMeasurable (U/L)
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hb z).1.le]; exact (hb z).2)
  refine ⟨mg,gI,mb,⟨U/L,hb⟩,?_,?_⟩
  · rw [integral_prod_symm b bi]
    have h1 (y : B) : (∫ x,b (x,y) ∂μ)=1 := by
      change (∫ x,a (x,y)/Z y ∂μ) = 1
      simp_rw [div_eq_mul_inv]
      rw [integral_mul_const,← div_eq_mul_inv]
      exact div_self ((hL.trans_le (hZ y).1).ne')
    simp [h1]
  · intro z
    change f z.1 + (-ε)*Real.log (Z z.2) = c z+ε*Real.log (a z/Z z.2)
    rw [Real.log_div ((hL.trans_le (am z).1).ne') ((hL.trans_le (hZ z.2).1).ne')]
    dsimp [a]
    rw [Real.log_exp]
    field_simp [he.ne']
    ring

theorem semidual_weak_for_finite_objective
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : EntropyCouplings μ ν) (c : A×B → ℝ) (mc : Measurable c) (W : ℝ)
    (hc : ∀ z, 0 ≤ c z ∧ c z ≤ W) (ε : ℝ) (he : 0 < ε) (f : A → ℝ) (mf : Measurable f)
    (K : ℝ) (hK : ∀ x, ‖f x‖ ≤ K) (hFin : probabilityRelativeEntropy p.val (μ.prod ν) ≠ ∞) :
    (∫ x,f x ∂μ)+(∫ y,columnPotential μ c ε f y ∂ν) ≤ (gibbsEnergy c ε p).toReal := by
  obtain ⟨_,gi,bm,⟨C,hC⟩,hOne,hG⟩ := columnGibbs_probability_certificate μ ν c mc W hc ε he f mf K hK
  have hAc := relative_entropy_ne_top_implies_ac _ _ hFin
  obtain ⟨_,hp⟩ := gibbsEnergy_toReal_of_cost p c mc W hc ε he.le hFin
  obtain ⟨_,hCost,hPos,_⟩ := gibbs_finite_objective_exact μ ν p c mc W hc f (columnPotential μ c ε f)
    (Integrable.of_bound mf.aestronglyMeasurable K (Eventually.of_forall hK)) gi ε he
    (columnGibbsDensity μ c ε f) bm C hC (Eventually.of_forall hG) hOne hAc hFin
  rw [hp,hCost]
  exact le_add_of_nonneg_right hPos

#print axioms columnGibbs_probability_certificate
#print axioms semidual_weak_for_finite_objective
end SemiDual
section SemiDualAttainment
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem exact_columns_force_columnPotential
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : A×B → ℝ) (mc : Measurable c) (ε : ℝ) (he : 0 < ε)
    (f : A → ℝ) (g : B → ℝ) (mf : Measurable f) (mg : Measurable g)
    (b : A×B → ℝ) (mb : Measurable b) (hb : ∀ z, 0 < b z)
    (hG : ∀ᵐ z ∂μ.prod ν, f z.1+g z.2=c z+ε*Real.log (b z))
    (hCols : ∀ y, (∫ x,b (x,y) ∂μ)=1) :
    columnPotential μ c ε f =ᵐ[ν] g := by
  have hS : MeasurableSet {z : A×B | f z.1+g z.2=c z+ε*Real.log (b z)} :=
    measurableSet_eq_fun ((mf.comp measurable_fst).add (mg.comp measurable_snd))
      (mc.add ((Real.measurable_log.comp mb).const_mul _))
  have hey := (Measure.ae_ae_comm (p:=fun x y => f x+g y=c (x,y)+ε*Real.log (b (x,y))) hS).mp
    (Measure.ae_ae_of_ae_prod hG)
  filter_upwards [hey] with y hy
  let a (x : A) := Real.exp ((f x-c (x,y))/ε)
  have hx : (fun x => b (x,y)) =ᵐ[μ] (fun x => a x * Real.exp (g y/ε)) := by
    filter_upwards [hy] with x hx
    have hE : Real.log (b (x,y)) = (f x-c (x,y))/ε+g y/ε := by
      have E := (eq_div_iff he.ne').mpr (show Real.log (b (x,y))*ε = f x-c (x,y)+g y by linarith)
      rw [E,add_div]
    rw [← Real.exp_add,← hE,Real.exp_log (hb (x,y))]
  have hZ := integral_congr_ae hx
  rw [hCols y,integral_mul_const] at hZ
  change 1 = columnPartition μ c ε f y * Real.exp (g y/ε) at hZ
  have n : Real.exp (g y/ε) ≠ 0 := (Real.exp_pos _).ne'
  have hm : columnPartition μ c ε f y = (Real.exp (g y/ε))⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff n).mpr hZ.symm
  change -ε*Real.log (columnPartition μ c ε f y) = g y
  rw [hm,Real.log_inv,Real.log_exp]
  field_simp [he.ne']

#print axioms exact_columns_force_columnPotential
end SemiDualAttainment

section WarmExact
variable {R : Ω → Ω → Prop} {μ ν : Measure Ω}

def invariantObservable (R : Ω → Ω → Prop) (f : Ω → ℝ) : Prop :=
  Measurable f ∧ (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) ∧ ∀ ⦃x y⦄, R x y → f x=f y

set_option maxHeartbeats 1000000 in
theorem warm_equivalence_entropy_exact
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ε : ℝ) (he : 0 < ε) :
    let k := Real.exp (1/ε)-1
    let p (i : SharedClass R μ ν) := μ.real (sharedCell i)
    let q (i : SharedClass R μ ν) := ν.real (sharedCell i)
    let c := equivalenceCost R
    ∃ (t : ℝ), 0 < t ∧ t ≤ 1 ∧ (t+(∑' i,diagonalRoot k (p i) (q i) t)=1) ∧
    ∃ (π : EntropyCouplings μ ν),
      π.val = (μ.prod ν).withDensity
        (fun z => ENNReal.ofReal (mainDensity (R:=R) k t p q
          (fun i => diagonalRoot k (p i) (q i) t) z)) ∧
      probabilityRelativeEntropy π.val (μ.prod ν) ≠ ∞ ∧
      (∀ ρ : EntropyCouplings μ ν, gibbsEnergy c ε π ≤ gibbsEnergy c ε ρ ∧
        (gibbsEnergy c ε ρ = gibbsEnergy c ε π ↔ ρ=π)) ∧
      IsGreatest {v | ∃ f : Ω → ℝ, invariantObservable R f ∧
        v=(∫ x,f x ∂μ)+(∫ y,columnPotential μ c ε f y ∂ν)} (gibbsEnergy c ε π).toReal := by
  let k := Real.exp (1/ε)-1
  let p (i : SharedClass R μ ν) := μ.real (sharedCell i)
  let q (i : SharedClass R μ ν) := ν.real (sharedCell i)
  let c := equivalenceCost R
  have hk : 0 < k := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have pp (i : SharedClass R μ ν) : 0 < p i :=
    ENNReal.toReal_pos i.property.ne' (measure_ne_top _ _)
  have qp (i : SharedClass R μ ν) : 0 < q i :=
    ENNReal.toReal_pos i.val.property.ne' (measure_ne_top _ _)
  obtain ⟨sp,hp1⟩ := sharedCell_masses (μ:=μ) (ν:=ν) h hR μ
  obtain ⟨sq,hq1⟩ := sharedCell_masses (μ:=μ) (ν:=ν) h hR ν
  obtain ⟨t,ht,h1,hBalance⟩ := countable_scalar_balance k hk p q pp qp sp sq hp1 hq1
  let d (i : SharedClass R μ ν) := diagonalRoot k (p i) (q i) t
  have d0 (i : SharedClass R μ ν) : 0 ≤ d i := (diagonalRoot_exact k (p i) (q i) t hk (pp i) (qp i) ht.le).1.le
  have dlt (i : SharedClass R μ ν) : d i < min (p i) (q i) :=
    diagonalRoot_lt_min k (p i) (q i) t hk (pp i) (qp i) ht
  have pd (i : SharedClass R μ ν) : 0 ≤ d i ∧ d i < p i := ⟨d0 i,(dlt i).trans_le (min_le_left _ _)⟩
  have qd (i : SharedClass R μ ν) : 0 ≤ d i ∧ d i < q i := ⟨d0 i,(dlt i).trans_le (min_le_right _ _)⟩
  have dEq (i : SharedClass R μ ν) : t*d i=k*(p i-d i)*(q i-d i) :=
    (diagonalRoot_exact k (p i) (q i) t hk (pp i) (qp i) ht.le).2.2
  let b := mainDensity (R:=R) k t p q d
  let P := μ.prod ν
  let π := P.withDensity (fun z => ENNReal.ofReal (b z))
  obtain ⟨πX,πY,bI⟩ := scalar_balanced_density_is_physical h hR k t hk.le ht p q d
    (fun _ => rfl) (fun _ => rfl) pp qp pd qd dEq hBalance
  let πp : EntropyCouplings μ ν := ⟨π,πX,πY⟩
  have hπP : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ,πX,measure_univ]⟩
  obtain ⟨f,g,mf,mg,⟨C,hC⟩,hInv,hG⟩ := balanced_equivalence_potentials h hR ε t he ht p q d
    (fun _ => rfl) (fun _ => rfl) pp qp pd qd dEq hBalance
  have bm := mainDensity_measurable h hR k t p q d
  have bB := mainDensity_bounded k t hk.le ht p q d pp qp pd qd
  obtain ⟨_,hVal,hUnique⟩ := physical_Gibbs_certifies_unique_minimum μ ν πp c
    (equivalenceCost_measurable hR) 1 (equivalenceCost_bounds R)
    f g (Integrable.of_bound mf.aestronglyMeasurable C (Eventually.of_forall fun x => (hC x).1))
    (Integrable.of_bound mg.aestronglyMeasurable C (Eventually.of_forall fun x => (hC x).2))
    ε he b bm ((1+k)/t) bB hG bI rfl
  have hDom : π ≤ ENNReal.ofReal ((1+k)/t) • P := by
    unfold π
    rw [← withDensity_const]
    exact withDensity_mono (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal (bB z).2)
  have hFin := bounded_density_relative_entropy_finite π P (ENNReal.ofReal ((1+k)/t)) ENNReal.ofReal_ne_top hDom
  refine ⟨t,ht,h1,hBalance,πp,rfl,hFin,hUnique,?_,?_⟩
  · refine ⟨f,⟨mf,⟨C,fun x => (hC x).1⟩,fun x y hxy => (hInv hxy).1⟩,?_⟩
    have hCols := density_gibbs_columns h hR μ k t ht p (fun _ => rfl) q d pp qp pd qd dEq hBalance
    have hAE := exact_columns_force_columnPotential μ ν c (equivalenceCost_measurable hR)
      ε he f g mf mg b bm (fun z => (bB z).1) hG hCols
    rw [integral_congr_ae hAE,hVal]
  · intro v hv
    obtain ⟨f,⟨mf,⟨C,hC⟩,_⟩,hVal⟩ := hv
    exact hVal.le.trans (semidual_weak_for_finite_objective μ ν πp c (equivalenceCost_measurable hR)
      1 (equivalenceCost_bounds R) ε he f mf C hC hFin)

#print axioms warm_equivalence_entropy_exact
end WarmExact
section ScalarUniqueness
variable {I : Type*}

theorem diagonalRoot_strictAntiOn (k p q : ℝ) (hk : 0 < k) (hp : 0 < p) (hq : 0 < q) :
    StrictAntiOn (diagonalRoot k p q) (Ioi 0) := by
  intro t ht u hu htu
  let dt := diagonalRoot k p q t
  let du := diagonalRoot k p q u
  obtain ⟨d0,d1,et⟩ := diagonalRoot_exact k p q t hk hp hq (le_of_lt ht)
  obtain ⟨e0,e1,eu⟩ := diagonalRoot_exact k p q u hk hp hq (le_of_lt hu)
  by_contra! hD
  have b1 : p-du ≤ p-dt := by linarith
  have b2 : q-du ≤ q-dt := by linarith
  have b3 : 0 ≤ q-du := sub_nonneg.mpr (e1.trans (min_le_right _ _))
  have b4 : 0 ≤ p-dt := sub_nonneg.mpr (d1.trans (min_le_left _ _))
  have H := mul_le_mul b1 b2 b3 b4
  have H' := mul_le_mul_of_nonneg_left H hk.le
  change k*((p-du)*(q-du)) ≤ k*((p-dt)*(q-dt)) at H'
  rw [← mul_assoc,← mul_assoc,← eu,← et] at H'
  have h1 := mul_lt_mul_of_pos_right htu e0
  have h2 := mul_le_mul_of_nonneg_left hD (le_of_lt ht)
  exact (not_lt_of_ge H') (h2.trans_lt h1)

theorem scalar_balance_strict_unique (k : ℝ) (hk : 0 < k) (p q : I → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (sp : Summable p) (hp1 : (∑' i,p i) ≤ 1)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (he : t+(∑' i, diagonalRoot k (p i) (q i) t)=1)
    (hf : u+(∑' i, diagonalRoot k (p i) (q i) u)=1) : t=u := by
  let d (v : ℝ) (i : I) := diagonalRoot k (p i) (q i) v
  let T (v : ℝ) (i : I) := (p i-d v i)/v
  have fS (v : ℝ) (hv : 0 < v) : Summable (d v) := sp.of_nonneg_of_le (fun i =>
    (diagonalRoot_exact k (p i) (q i) v hk (hp i) (hq i) hv.le).1.le)
    (fun i => (diagonalRoot_exact k (p i) (q i) v hk (hp i) (hq i) hv.le).2.1.trans (min_le_left _ _))
  have ff (v : ℝ) (hv : 0 < v) (i : I) :
      T v i = d v i/(k*(q i-d v i)) := by
    have hd := diagonalRoot_lt_min k (p i) (q i) v hk (hp i) (hq i) hv
    have vq : 0 < q i-d v i := sub_pos.mpr (hd.trans_le (min_le_right _ _))
    have eq := (diagonalRoot_exact k (p i) (q i) v hk (hp i) (hq i) hv.le).2.2
    change (p i-d v i)/v = d v i/(k*(q i-d v i))
    exact (div_eq_div_iff hv.ne' (mul_ne_zero hk.ne' vq.ne')).mpr (by nlinarith)
  have fg (v : ℝ) (hv : 0 < v) (hE : v+(∑' i,d v i)=1) :
      Summable (T v) ∧ (∑' i,T v i)+(1-(∑' i,p i))/v = 1 := by
    have S := (sp.sub (fS v hv)).div_const v
    refine ⟨S,?_⟩
    change (∑' i,(p i-d v i)/v)+(1-(∑' i,p i))/v = 1
    rw [tsum_div_const,sp.tsum_sub (fS v hv),← add_div]
    field_simp [hv.ne']
    linarith
  have impossible {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
      (hE : a + (∑' i,d a i) = 1) (hF : b + (∑' i,d b i) = 1) (hab : a < b) : False := by
    by_cases hn : Nonempty I
    · obtain ⟨i⟩ := hn
      have hT (i : I) : T b i < T a i := by
        have hHi := diagonalRoot_strictAntiOn k (p i) (q i) hk (hp i) (hq i) ha hb hab
        have db := (diagonalRoot_exact k (p i) (q i) b hk (hp i) (hq i) hb.le).1
        have hDenA : 0 < k*(q i-d a i) := mul_pos hk (sub_pos.mpr
          ((diagonalRoot_lt_min k (p i) (q i) a hk (hp i) (hq i) ha).trans_le (min_le_right _ _)))
        rw [ff a ha,ff b hb]
        apply lt_of_le_of_lt _ ((div_lt_div_iff_of_pos_right hDenA).mpr hHi)
        apply div_le_div_of_nonneg_left db.le hDenA
        apply mul_le_mul_of_nonneg_left _ hk.le
        exact sub_le_sub_left hHi.le _
      obtain ⟨Sa,haS⟩ := fg a ha hE
      obtain ⟨Sb,hbS⟩ := fg b hb hF
      have hLs := Sb.tsum_lt_tsum (fun i => (hT i).le) (hT i) Sa
      have hRs : (1-(∑' i,p i))/b ≤ (1-(∑' i,p i))/a :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hp1) ha hab.le
      linarith
    · let := not_nonempty_iff.mp hn
      simp at hE hF
      linarith
  rcases lt_trichotomy t u with h | h | h
  · exact (impossible ht hu he hf h).elim
  · exact h
  · exact (impossible hu ht hf he h).elim

#print axioms scalar_balance_strict_unique
end ScalarUniqueness
section ColdScalar
variable {I E : Type*}

set_option maxHeartbeats 1000000 in
theorem cold_diagonal_l1
    {l : Filter E} [l.IsCountablyGenerated] (k t : E → ℝ) (hK : Tendsto k l atTop)
    (ht : ∀ᶠ e in l, 0 ≤ t e ∧ t e ≤ 1) (p q : I → ℝ) [Countable I]
    (hp : ∀ i, 0 < p i ∧ p i ≤ 1) (hq : ∀ i, 0 < q i) (sp : Summable p) :
    let m (i : I) := min (p i) (q i)
    let d (e : E) (i : I) := diagonalRoot (k e) (p i) (q i) (t e)
    (∀ i, Tendsto (fun e => d e i) l (𝓝 (m i))) ∧
    Tendsto (fun e => ∑' i, |d e i-m i|) l (𝓝 0) ∧
    Tendsto (fun e => ∑' i,d e i) l (𝓝 (∑' i,m i)) := by
  let m (i : I) := min (p i) (q i)
  let d (e : E) (i : I) := diagonalRoot (k e) (p i) (q i) (t e)
  have m0 (i : I) : 0 ≤ m i := le_min (hp i).1.le (hq i).le
  have ms : Summable m := sp.of_nonneg_of_le m0 (fun _ => min_le_left _ _)
  have hpos : ∀ᶠ e in l, 0 < k e := hK.eventually (eventually_gt_atTop 0)
  have hc : ∀ᶠ e in l, ∀ i, 0 ≤ d e i ∧ d e i ≤ m i := by
    filter_upwards [hpos,ht] with e he hte i
    obtain ⟨h0,h1,_⟩ := diagonalRoot_exact (k e) (p i) (q i) (t e) he (hp i).1 (hq i) hte.1
    exact ⟨h0.le,h1⟩
  have hdi (i : I) : Tendsto (fun e => d e i) l (𝓝 (m i)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hkLarge : ∀ᶠ e in l, 1/δ^2 < k e := hK.eventually (eventually_gt_atTop _)
    filter_upwards [hpos,ht,hkLarge,hc] with e he hte hlarge hce
    have hSq := diagonalRoot_cold_error (k e) (p i) (q i) (t e) he (hp i).1 (hq i) hte.1 hte.2 (hp i).2
    have hδ2 : 0 < δ^2 := by positivity
    have hSmall : 1/k e < δ^2 := by
      apply (div_lt_iff₀ he).mpr
      have h1 := (div_lt_iff₀ hδ2).mp hlarge
      simpa [mul_comm] using h1
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hce i).2)]
    by_contra! hn
    nlinarith [show (m i-d e i)^2 ≤ 1/k e from hSq, (hce i).2]
  let : MeasurableSpace I := ⊤
  let : MeasurableSingletonClass I := ⟨fun _ => MeasurableSet.of_discrete⟩
  let M (i : I) := ENNReal.ofReal (m i)
  have hM : (∫⁻ i,M i ∂(Measure.count : Measure I)) ≠ ∞ := by
    rw [lintegral_count]
    let nm (i : I) : NNReal := NNReal.mk (m i) (m0 i)
    have en (i : I) : M i = (nm i : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (m0 i)
    simp_rw [en]
    have hS : Summable nm := NNReal.summable_coe.mp ms
    rw [← ENNReal.coe_tsum hS]
    exact ENNReal.coe_ne_top
  have hErr (i : I) : Tendsto (fun e => ENNReal.ofReal |d e i-m i|) l (𝓝 0) := by
    have h : Tendsto (fun e => d e i-m i) l (𝓝 (m i-m i)) :=
      (hdi i).sub tendsto_const_nhds
    simpa only [Function.comp_def,sub_self,Real.norm_eq_abs,norm_zero,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h.norm
  have hD :=
    tendsto_lintegral_filter_of_dominated_convergence (μ:=(Measure.count : Measure I))
      (F:=fun e i => ENNReal.ofReal |d e i-m i|) (f:=fun _ => 0) M
      (Eventually.of_forall fun _ => measurable_of_countable _)
      (hc.mono fun e he => Eventually.of_forall fun i => ENNReal.ofReal_le_ofReal (by
        rw [abs_of_nonpos (sub_nonpos.mpr (he i).2)]; linarith [(he i).1])) hM
      (Eventually.of_forall hErr)
  simp only [lintegral_count,tsum_zero] at hD
  have hDR := (ENNReal.continuousAt_toReal (by norm_num : (0:ℝ≥0∞) ≠ ∞)).tendsto.comp hD
  have hL1 : Tendsto (fun e => ∑' i,|d e i-m i|) l (𝓝 0) := by
    change Tendsto (fun e => (∑' i,ENNReal.ofReal |d e i-m i|).toReal) l (𝓝 (0:ℝ)) at hDR
    simp_rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal (abs_nonneg _)] at hDR
    exact hDR
  refine ⟨hdi,hL1,?_⟩
  have hm : (fun e => (∑' i,m i)-(∑' i,|d e i-m i|)) =ᶠ[l] fun e => (∑' i,d e i) := by
    filter_upwards [hc] with e he
    have sd : Summable (d e) := ms.of_nonneg_of_le (fun i => (he i).1) (fun i => (he i).2)
    simp_rw [abs_of_nonpos (sub_nonpos.mpr (he _).2),neg_sub]
    rw [ms.tsum_sub sd]
    ring
  have tlim : Tendsto (fun e => (∑' i,m i)-(∑' i,|d e i-m i|)) l (𝓝 ((∑' i,m i)-0)) :=
    tendsto_const_nhds.sub hL1
  rw [sub_zero] at tlim
  exact tlim.congr' hm

#print axioms cold_diagonal_l1
end ColdScalar
section CellFormula
open ProbabilityTheory
variable {R : Ω → Ω → Prop} {μ ν : Measure Ω}

noncomputable def remainingCellMass (ρ : Measure Ω) (d : SharedClass R μ ν → ℝ)
    (i : CellIndex R μ ν) : ℝ := ρ.real (fullCell i) - i.elim 0 d

noncomputable def sharedDiagonalMass (d : SharedClass R μ ν → ℝ)
    (i j : CellIndex R μ ν) : ℝ :=
  match i with
  | none => 0
  | some i => if j=some i then d i else 0

noncomputable def physicalCellMass (d : SharedClass R μ ν → ℝ) (t : ℝ)
    (i j : CellIndex R μ ν) : ℝ :=
  remainingCellMass μ d i * remainingCellMass ν d j / t + sharedDiagonalMass d i j

private theorem densityConstant_on_each_cell (h : Equivalence R)
    (p q d : SharedClass R μ ν → ℝ) (k t : ℝ) (i j : CellIndex R μ ν)
    (z : Ω×Ω) (hz : z ∈ fullCell i ×ˢ fullCell j) :
    mainDensity (R:=R) k t p q d z =
      retainedRatio p d i * retainedRatio q d j / t *
        (if ∃ ii : SharedClass R μ ν, i=some ii ∧ j=some ii then 1+k else 1) := by
  have hi := (fullCell_code h i z.1).mpr hz.1
  have hj := (fullCell_code h j z.2).mpr hz.2
  simp [mainDensity,hi,hj,mem_positiveClassBand_iff h]

private theorem density_times_cell_product_eq_scalar
    (p q d : SharedClass R μ ν → ℝ)
    (hp : ∀ i, p i = μ.real (sharedCell i)) (hq : ∀ i, q i = ν.real (sharedCell i))
    (hpP : ∀ i, p i ≠ 0) (hqP : ∀ i, q i ≠ 0) (k t : ℝ) (ht : t ≠ 0)
    (hEq : ∀ i, t*d i=k*(p i-d i)*(q i-d i)) (i j : CellIndex R μ ν) :
    (retainedRatio p d i * retainedRatio q d j / t *
      (if ∃ ii : SharedClass R μ ν, i=some ii ∧ j=some ii then 1+k else 1))*
      (μ.real (fullCell i)*ν.real (fullCell j)) = physicalCellMass d t i j := by
  have hi : retainedRatio p d i*μ.real (fullCell i) = remainingCellMass μ d i := by
    cases i with
    | none => simp [retainedRatio,remainingCellMass]
    | some i =>
      change (p i-d i)/p i*μ.real (sharedCell i)=μ.real (sharedCell i)-d i
      rw [← hp i]
      exact div_mul_cancel₀ _ (hpP i)
  have hj : retainedRatio q d j*ν.real (fullCell j) = remainingCellMass ν d j := by
    cases j with
    | none => simp [retainedRatio,remainingCellMass]
    | some i =>
      change (q i-d i)/q i*ν.real (sharedCell i)=ν.real (sharedCell i)-d i
      rw [← hq i]
      exact div_mul_cancel₀ _ (hqP i)
  have hF := calc
    retainedRatio p d i * retainedRatio q d j / t * (μ.real (fullCell i)*ν.real (fullCell j)) =
        (retainedRatio p d i*μ.real (fullCell i))*(retainedRatio q d j*ν.real (fullCell j))/t := by ring
    _ = remainingCellMass μ d i*remainingCellMass ν d j/t := by rw [hi,hj]
  split_ifs with hz
  · obtain ⟨a,hi',hj'⟩ := hz
    rw [hi',hj'] at hF ⊢
    have hd : remainingCellMass μ d (some a)*remainingCellMass ν d (some a)/t * k = d a := by
      change (μ.real (sharedCell a)-d a)*(ν.real (sharedCell a)-d a)/t*k = d a
      rw [← hp a,← hq a]
      field_simp [ht]
      nlinarith [hEq a]
    unfold physicalCellMass
    rw [show sharedDiagonalMass d (some a) (some a)=d a by simp [sharedDiagonalMass]]
    nlinarith [congrArg (fun v : ℝ => v*(1+k)) hF,hd]
  · rw [mul_one,hF]
    unfold physicalCellMass
    have hh : sharedDiagonalMass d i j = 0 := by
      cases i with
      | none => rfl
      | some a => exact ite_eq_right (fun he => hz ⟨a,rfl,he⟩)
    rw [hh,add_zero]

theorem exact_temperature_cell_formula
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k t : ℝ) (hk : 0 ≤ k) (ht : 0 < t)
    (p q d : SharedClass R μ ν → ℝ)
    (hp : ∀ i, p i = μ.real (sharedCell i)) (hq : ∀ i, q i = ν.real (sharedCell i))
    (hpP : ∀ i, 0 < p i) (hqP : ∀ i, 0 < q i)
    (hpd : ∀ i, 0 ≤ d i ∧ d i < p i) (hqd : ∀ i, 0 ≤ d i ∧ d i < q i)
    (hEq : ∀ i, t*d i=k*(p i-d i)*(q i-d i)) (i j : CellIndex R μ ν) :
    let π := (μ.prod ν).withDensity (fun z => ENNReal.ofReal (mainDensity (R:=R) k t p q d z))
    (π.restrict (fullCell i ×ˢ fullCell j)) =
      ENNReal.ofReal (physicalCellMass d t i j) •
        (ProbabilityTheory.cond μ (fullCell i)).prod (ProbabilityTheory.cond ν (fullCell j)) := by
  let b := mainDensity (R:=R) k t p q d
  let C := fullCell i ×ˢ fullCell j
  let P := μ.prod ν
  let v := retainedRatio p d i*retainedRatio q d j/t *
    (if ∃ ii : SharedClass R μ ν, i=some ii ∧ j=some ii then 1+k else 1)
  have v0 : 0 ≤ v := by
    unfold v
    split_ifs
    · exact mul_nonneg (div_nonneg (mul_nonneg (retainedRatio_bounds p d hpP hpd i).1.le
        (retainedRatio_bounds q d hqP hqd j).1.le) ht.le) (by positivity)
    · exact mul_nonneg (div_nonneg (mul_nonneg (retainedRatio_bounds p d hpP hpd i).1.le
        (retainedRatio_bounds q d hqP hqd j).1.le) ht.le) zero_le_one
  have cm : MeasurableSet C := (fullCell_measurable h hR i).prod (fullCell_measurable h hR j)
  have eq : (fun z => ENNReal.ofReal (b z)) =ᵐ[P.restrict C] (fun _ => ENNReal.ofReal v) := 
    (ae_restrict_mem cm).mono fun z hz => congrArg ENNReal.ofReal (densityConstant_on_each_cell h p q d k t i j z hz)
  have hi := density_times_cell_product_eq_scalar p q d hp hq (fun i => (hpP i).ne')
    (fun i => (hqP i).ne') k t ht.ne' hEq i j
  change v*(μ.real (fullCell i)*ν.real (fullCell j)) = _ at hi
  dsimp only
  rw [restrict_withDensity cm,withDensity_congr_ae eq,withDensity_const,conditional_rectangle_measure,
    ProbabilityTheory.cond,smul_smul]
  change ENNReal.ofReal v • P.restrict C =
    (ENNReal.ofReal (physicalCellMass d t i j)*(P C)⁻¹) • P.restrict C
  by_cases hn : P C = 0
  · have hZ : P.restrict C = 0 := Measure.restrict_eq_zero.mpr hn
    simp [hZ]
  · have hM : ENNReal.ofReal (physicalCellMass d t i j) = ENNReal.ofReal v*P C := by
      rw [← hi,ENNReal.ofReal_mul v0,ENNReal.ofReal_mul (measureReal_nonneg),
        Measure.real_def,Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [show P C = μ (fullCell i)*ν (fullCell j) from Measure.prod_prod (fullCell i) (fullCell j)]
    rw [hM,← div_eq_mul_inv,ENNReal.mul_div_cancel_right hn (measure_ne_top _ _)]

#print axioms exact_temperature_cell_formula
end CellFormula
section ColdDensity
variable {R : Ω → Ω → Prop} {μ ν : Measure Ω}

noncomputable def diagonalDensity (p q d : SharedClass R μ ν → ℝ) (z : Ω×Ω) : ℝ :=
  match commonClassCode (R:=R) μ ν z.1 with
  | none => 0
  | some i =>
    if commonClassCode (R:=R) μ ν z.2 = some i then d i/(p i*q i) else 0

theorem diagonalDensity_measurable (h : Equivalence R)
    (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2}) [SFinite ν]
    (p q d : SharedClass R μ ν → ℝ) : Measurable (diagonalDensity p q d) := by
  let := countable_shared_classes h hR μ ν
  let : MeasurableSpace (CellIndex R μ ν) := ⊤
  let : MeasurableSingletonClass (CellIndex R μ ν) := ⟨fun _ => by exact MeasurableSet.of_discrete⟩
  let a := commonClassCode (R:=R) μ ν
  have ma : Measurable a := commonClassCode_measurable h hR μ ν
  let u (i j : CellIndex R μ ν) : ℝ :=
    match i with
    | none => 0
    | some i => if j=some i then d i/(p i*q i) else 0
  exact (measurable_of_countable (f:=fun z : CellIndex R μ ν × CellIndex R μ ν => u z.1 z.2)).comp
    ((ma.comp measurable_fst).prodMk (ma.comp measurable_snd))

theorem diagonalDensity_outside_band (h : Equivalence R) (p q d : SharedClass R μ ν → ℝ)
    (z : Ω×Ω) (hz : z ∉ positiveClassBand (R:=R) μ ν) : diagonalDensity p q d z = 0 := by
  rw [mem_positiveClassBand_iff h] at hz
  unfold diagonalDensity
  split
  · rfl
  · rename_i i hi
    exact ite_eq_right (fun hj => hz ⟨i,hi,hj⟩)

theorem diagonalDensity_inside_cell (h : Equivalence R) (p q d : SharedClass R μ ν → ℝ)
    (i : SharedClass R μ ν) (z : Ω×Ω) (hz : z ∈ sharedCell i ×ˢ sharedCell i) :
    diagonalDensity p q d z = d i/(p i*q i) := by
  unfold diagonalDensity
  rw [(commonClassCode_eq_some h μ ν z.1 i).mpr hz.1]
  simp [(commonClassCode_eq_some h μ ν z.2 i).mpr hz.2]

theorem diagonalDensity_integral (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p q d : SharedClass R μ ν → ℝ) (hp : ∀ i, p i = μ.real (sharedCell i))
    (hq : ∀ i, q i = ν.real (sharedCell i)) (hP : ∀ i, 0 < p i) (hQ : ∀ i, 0 < q i)
    (hd : ∀ i, 0 ≤ d i) :
    (∫⁻ z, ENNReal.ofReal (diagonalDensity p q d z) ∂μ.prod ν) =
      ∑' i, ENNReal.ofReal (d i) := by
  let := countable_shared_classes h hR μ ν
  let P := μ.prod ν
  let U := positiveClassBand (R:=R) μ ν
  have hU := positiveClassBand_measurable h hR μ ν
  have he : (fun z => ENNReal.ofReal (diagonalDensity p q d z)) =
      U.indicator (fun z => ENNReal.ofReal (diagonalDensity p q d z)) := by
    funext z
    by_cases H : z ∈ U
    · rw [indicator_of_mem H]
    · rw [indicator_of_notMem H,diagonalDensity_outside_band h p q d z H,ENNReal.ofReal_zero]
  rw [he,lintegral_indicator hU]
  have hs (i : SharedClass R μ ν) : MeasurableSet (sharedCell i ×ˢ sharedCell i) :=
    (sharedCell_measurable hR i).prod (sharedCell_measurable hR i)
  have hds : Pairwise (fun i j : SharedClass R μ ν =>
      Disjoint (sharedCell i ×ˢ sharedCell i) (sharedCell j ×ˢ sharedCell j)) := by
    intro i j hIJ
    exact Set.disjoint_left.2 fun z hi hj =>
      Set.disjoint_left.mp (sharedCell_pairwiseDisjoint h μ ν hIJ) hi.1 hj.1
  change (∫⁻ z in ⋃ i : SharedClass R μ ν, sharedCell i ×ˢ sharedCell i,
    ENNReal.ofReal (diagonalDensity p q d z) ∂P) = _
  rw [lintegral_iUnion hs hds]
  apply tsum_congr
  intro i
  have hA : (fun z => ENNReal.ofReal (diagonalDensity p q d z)) =ᵐ[P.restrict (sharedCell i ×ˢ sharedCell i)]
      fun _ => ENNReal.ofReal (d i/(p i*q i)) :=
    (ae_restrict_mem (hs i)).mono fun z hz => congrArg ENNReal.ofReal (diagonalDensity_inside_cell h p q d i z hz)
  rw [lintegral_congr_ae hA,setLIntegral_const]
  change ENNReal.ofReal (d i/(p i*q i))*P (sharedCell i ×ˢ sharedCell i)=_
  have hW : P (sharedCell i ×ˢ sharedCell i) = ENNReal.ofReal (p i*q i) := by
    rw [hp i,hq i,ENNReal.ofReal_mul measureReal_nonneg,Measure.real_def,Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact Measure.prod_prod _ _
  rw [hW,← ENNReal.ofReal_mul (div_nonneg (hd i) (mul_pos (hP i) (hQ i)).le)]
  rw [div_mul_cancel₀ _ (mul_ne_zero (hP i).ne' (hQ i).ne')]

noncomputable def residualDensity (p q d : SharedClass R μ ν → ℝ) (t : ℝ) (z : Ω×Ω) : ℝ :=
  retainedRatio p d (commonClassCode (R:=R) μ ν z.1) *
      retainedRatio q d (commonClassCode (R:=R) μ ν z.2) / t

theorem split_balanced_density (h : Equivalence R) (p q d : SharedClass R μ ν → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (k t : ℝ) (ht : 0 < t)
    (hEq : ∀ i, t*d i=k*(p i-d i)*(q i-d i)) (z : Ω×Ω) :
    mainDensity (R:=R) k t p q d z = residualDensity p q d t z+diagonalDensity p q d z := by
  by_cases hz : z ∈ positiveClassBand (R:=R) μ ν
  · have ⟨i,hi⟩ := mem_iUnion.mp hz
    rw [diagonalDensity_inside_cell h p q d i z hi]
    have hu := (commonClassCode_eq_some h μ ν z.1 i).mpr hi.1
    have hv := (commonClassCode_eq_some h μ ν z.2 i).mpr hi.2
    rw [mainDensity,residualDensity,hu,hv,ite_eq_left hz]
    simp only [retainedRatio]
    field_simp [(hp i).ne',(hq i).ne',ht.ne']
    linarith [hEq i]
  · rw [diagonalDensity_outside_band h p q d z hz,add_zero,mainDensity,residualDensity,ite_eq_right hz,mul_one]

#print axioms diagonalDensity_integral
#print axioms split_balanced_density
end ColdDensity
section ColdActual
variable {R : Ω → Ω → Prop} {μ ν : Measure Ω}
theorem retainedRatio_integral_weak (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] [SFinite ν]
    (d : SharedClass R μ ν → ℝ)
    (hp : ∀ i : SharedClass R μ ν, 0 < ρ.real (sharedCell i))
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ ρ.real (sharedCell i)) :
    (∫ x, retainedRatio (fun i => ρ.real (sharedCell i)) d (commonClassCode (R:=R) μ ν x) ∂ρ)
      = 1-(∑' i,d i) := by
  let p (i : SharedClass R μ ν) := ρ.real (sharedCell i)
  let u := retainedRatio p d
  let a := commonClassCode (R:=R) μ ν
  have hP (i : SharedClass R μ ν) : 0 < p i := hp i
  have hB (i : CellIndex R μ ν) : 0 ≤ u i ∧ u i ≤ 1 := by
    cases i with
    | none => exact ⟨zero_le_one,le_rfl⟩
    | some i => exact ⟨div_nonneg (sub_nonneg.mpr (hd i).2) (hp i).le,
        (div_le_iff₀ (hp i)).mpr (by change ρ.real (sharedCell i)-d i ≤ 1*ρ.real (sharedCell i); linarith [(hd i).1])⟩
  have mub : Measurable (u ∘ a) := commonClassCode_composition_measurable h hR u
  have hI : Integrable (u ∘ a) ρ :=
    Integrable.of_bound mub.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      change ‖u (a x)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (hB (a x)).1]
      exact (hB (a x)).2)
  rw [classCode_integral_eq_tsum h hR ρ u hI]
  let D : CellIndex R μ ν → ℝ := fun i => i.elim 0 d
  have e (i : CellIndex R μ ν) : ρ.real (fullCell i)*u i = ρ.real (fullCell i)-D i := by
    cases i with
    | none => simp [u, retainedRatio,D]
    | some i =>
      change p i*((p i-d i)/p i)=p i-d i
      field_simp [(hP i).ne']
  have sD : Summable d := (sharedCell_masses (μ:=μ) (ν:=ν) h hR ρ).1.of_nonneg_of_le
    (fun i => (hd i).1) (fun i => (hd i).2)
  have hSum := fullCell_masses (μ:=μ) (ν:=ν) h hR ρ
  have hOpt : HasSum D (∑' i,d i) := by
    apply (show Function.Injective (some : SharedClass R μ ν → CellIndex R μ ν) from Option.some_injective _).hasSum_iff ?_ |>.mp
    · exact sD.hasSum
    · intro j hj
      cases j with
      | none => rfl
      | some i => exact (hj ⟨i,rfl⟩).elim
  simp_rw [e]
  rw [hSum.summable.tsum_sub hOpt.summable,hSum.tsum_eq,hOpt.tsum_eq]


theorem residualDensity_measurable (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    [SFinite ν] (p q d : SharedClass R μ ν → ℝ) (t : ℝ) : Measurable (residualDensity p q d t) := by
  have hX := commonClassCode_composition_measurable h hR (retainedRatio p d)
  have hY := commonClassCode_composition_measurable h hR (retainedRatio q d)
  exact ((hX.comp measurable_fst).mul (hY.comp measurable_snd)).div_const _

theorem residualDensity_integral (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p q d : SharedClass R μ ν → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ i, p i = μ.real (sharedCell i)) (hq : ∀ i, q i = ν.real (sharedCell i))
    (hP : ∀ i, 0 < p i) (hQ : ∀ i, 0 < q i)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ min (p i) (q i)) (hSum : t+(∑' i,d i)=1) :
    (∫ z,residualDensity p q d t z ∂μ.prod ν) = t := by
  let a (x : Ω) := retainedRatio p d (commonClassCode (R:=R) μ ν x)
  let b (x : Ω) := retainedRatio q d (commonClassCode (R:=R) μ ν x)
  have hPD (i : SharedClass R μ ν) : 0 ≤ d i ∧ d i ≤ μ.real (sharedCell i) := by
    rw [← hp i]
    exact ⟨(hd i).1,(hd i).2.trans (min_le_left _ _)⟩
  have hQD (i : SharedClass R μ ν) : 0 ≤ d i ∧ d i ≤ ν.real (sharedCell i) := by
    rw [← hq i]
    exact ⟨(hd i).1,(hd i).2.trans (min_le_right _ _)⟩
  have ha : (∫ x,a x ∂μ) = t := by
    have e := retainedRatio_integral_weak (μ:=μ) (ν:=ν) h hR μ d (fun i => hp i ▸ hP i) hPD
    change (∫ x,retainedRatio p d (commonClassCode (R:=R) μ ν x) ∂μ)=t
    rw [funext hp,e]
    linarith
  have hb : (∫ x,b x ∂ν) = t := by
    have e := retainedRatio_integral_weak (μ:=μ) (ν:=ν) h hR ν d (fun i => hq i ▸ hQ i) hQD
    change (∫ x,retainedRatio q d (commonClassCode (R:=R) μ ν x) ∂ν)=t
    rw [funext hq,e]
    linarith
  change (∫ z,a z.1*b z.2/t ∂μ.prod ν)=t
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const,integral_prod_mul,ha,hb]
  rcases ht.eq_or_lt with hn | hn
  · simp [← hn]
  · exact mul_inv_cancel_right₀ hn.ne' _

theorem diagonalDensity_integrable (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p q d : SharedClass R μ ν → ℝ) (hp : ∀ i, p i = μ.real (sharedCell i))
    (hq : ∀ i, q i = ν.real (sharedCell i)) (hP : ∀ i, 0 < p i) (hQ : ∀ i, 0 < q i)
    (hd : ∀ i, 0 ≤ d i) (sd : Summable d) :
    Integrable (diagonalDensity p q d) (μ.prod ν) := by
  let P := μ.prod ν
  let b := diagonalDensity p q d
  have hn (z : Ω×Ω) : 0 ≤ b z := by
    change 0 ≤ diagonalDensity p q d z
    by_cases hz : z ∈ positiveClassBand (R:=R) μ ν
    · have ⟨i,hi⟩ := mem_iUnion.mp hz
      rw [diagonalDensity_inside_cell h p q d i z hi]
      exact div_nonneg (hd i) (mul_pos (hP i) (hQ i)).le
    · rw [diagonalDensity_outside_band h p q d z hz]
  have H : (∫⁻ z, ENNReal.ofReal (b z) ∂P) ≠ ∞ := by
    rw [diagonalDensity_integral h hR p q d hp hq hP hQ hd]
    let a (i : SharedClass R μ ν) : NNReal := NNReal.mk (d i) (hd i)
    have hh (i : SharedClass R μ ν) : ENNReal.ofReal (d i) = (a i : ℝ≥0∞) :=
      ENNReal.ofReal_eq_coe_nnreal (hd i)
    have sa : Summable a := NNReal.summable_coe.mp sd
    simp_rw [hh,← ENNReal.coe_tsum sa]
    exact ENNReal.coe_ne_top
  have bM := diagonalDensity_measurable h hR p q d
  have bI := integrable_toReal_of_lintegral_ne_top bM.ennreal_ofReal.aemeasurable H
  change Integrable b P
  exact (bI.congr (Eventually.of_forall fun z => ENNReal.toReal_ofReal (hn z)))

#print axioms residualDensity_integral
#print axioms diagonalDensity_integrable
end ColdActual
section ColdConvergence
variable {R : Ω → Ω → Prop} {μ ν : Measure Ω}

theorem residualDensity_nonnegative_bounded (p q d : SharedClass R μ ν → ℝ) (t : ℝ)
    (hT : 0 ≤ t) (hP : ∀ i, 0 < p i) (hQ : ∀ i, 0 < q i)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ min (p i) (q i)) :
    ∀ z, 0 ≤ residualDensity p q d t z ∧ residualDensity p q d t z ≤ 1/t := by
  have low (u : SharedClass R μ ν → ℝ) (hp : ∀ i, 0 < u i) (hu : ∀ i, d i ≤ u i)
      (i : CellIndex R μ ν) : 0 ≤ retainedRatio u d i ∧ retainedRatio u d i ≤ 1 := by
    cases i with
    | none => exact ⟨zero_le_one,le_rfl⟩
    | some i =>
      change 0 ≤ (u i-d i)/u i ∧ (u i-d i)/u i ≤ 1
      exact ⟨div_nonneg (sub_nonneg.mpr (hu i)) (hp i).le,
        (div_le_iff₀ (hp i)).mpr (by linarith [(hd i).1])⟩
  intro z
  have hX := low p hP (fun i => (hd i).2.trans (min_le_left _ _)) (commonClassCode (R:=R) μ ν z.1)
  have hY := low q hQ (fun i => (hd i).2.trans (min_le_right _ _)) (commonClassCode (R:=R) μ ν z.2)
  exact ⟨div_nonneg (mul_nonneg hX.1 hY.1) hT,
    div_le_div_of_nonneg_right ((mul_le_mul hX.2 hY.2 hY.1 zero_le_one).trans_eq (one_mul _)) hT⟩

private theorem diagonalDensity_increasing (h : Equivalence R) (p q d d' : SharedClass R μ ν → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hd : ∀ i, d i ≤ d' i) (z : Ω×Ω) :
    diagonalDensity p q d z ≤ diagonalDensity p q d' z := by
  by_cases hz : z∈positiveClassBand (R:=R) μ ν
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rw [diagonalDensity_inside_cell h p q d i z hi,diagonalDensity_inside_cell h p q d' i z hi]
    exact div_le_div_of_nonneg_right (hd i) (mul_pos (hp i) (hq i)).le
  · rw [diagonalDensity_outside_band h p q d z hz,diagonalDensity_outside_band h p q d' z hz]

theorem cold_density_total_L1
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Type*} {l : Filter E} [l.IsCountablyGenerated] (k t : E → ℝ)
    (hk : Tendsto k l atTop)
    (ht : ∀ᶠ e in l, 0 < t e ∧ t e ≤ 1)
    (p q : SharedClass R μ ν → ℝ)
    (hp : ∀ i, p i = μ.real (sharedCell i)) (hq : ∀ i, q i = ν.real (sharedCell i))
    (hP : ∀ i, 0 < p i) (hQ : ∀ i, 0 < q i)
    (hEq : ∀ᶠ e in l, t e + (∑' i,diagonalRoot (k e) (p i) (q i) (t e))=1) :
    let m (i : SharedClass R μ ν) := min (p i) (q i)
    let t₀ := 1-(∑' i,m i)
    let d (e : E) (i : SharedClass R μ ν) := diagonalRoot (k e) (p i) (q i) (t e)
    let b (e : E) (z : Ω×Ω) := residualDensity p q (d e) (t e) z+diagonalDensity p q (d e) z
    let b₀ (z : Ω×Ω) := residualDensity p q m t₀ z+diagonalDensity p q m z
    Tendsto (fun e => ∫ z, |b e z-b₀ z| ∂μ.prod ν) l (𝓝 0) ∧
    Integrable b₀ (μ.prod ν) ∧ (∀ z, 0 ≤ b₀ z) := by
  let J := SharedClass R μ ν
  let := countable_shared_classes h hR μ ν
  let P := μ.prod ν
  let m (i : J) := min (p i) (q i)
  let t₀ := 1-(∑' i,m i)
  let d (e : E) (i : J) := diagonalRoot (k e) (p i) (q i) (t e)
  let D (e : E) := diagonalDensity p q (d e)
  let D₀ := diagonalDensity p q m
  let B (e : E) := residualDensity p q (d e) (t e)
  let B₀ := residualDensity p q m t₀
  have dm (i : J) : 0 ≤ m i := le_min (hP i).le (hQ i).le
  have pAll : p = fun i => μ.real (sharedCell i) := funext hp
  have sp : Summable p := by rw [pAll]; exact (sharedCell_masses (μ:=μ) (ν:=ν) h hR μ).1
  have sm : Summable m := sp.of_nonneg_of_le dm (fun _ => min_le_left _ _)
  have hp1 (i : J) : p i ≤ 1 := by rw [hp i]; exact measureReal_le_one
  have hpS : (∑' i,p i) ≤ 1 := by rw [pAll]; exact (sharedCell_masses h hR μ).2
  have t0 : 0 ≤ t₀ :=
    sub_nonneg.mpr ((sm.tsum_le_tsum (fun _ => min_le_left _ _) sp).trans hpS)
  obtain ⟨dLim,_,ht₀⟩ := cold_diagonal_l1 k t hk (ht.mono fun _ h => ⟨h.1.le,h.2⟩)
    p q (fun i => ⟨hP i,hp1 i⟩) hQ sp
  have tLim : Tendsto t l (𝓝 t₀) := by
    have hm : (fun e => 1-(∑' i,d e i)) =ᶠ[l] t := hEq.mono fun e h => by
      change t e+(∑' i,d e i)=1 at h
      linarith
    exact (tendsto_const_nhds.sub ht₀).congr' hm
  have hdE : ∀ᶠ e in l, ∀ i, 0 ≤ d e i ∧ d e i ≤ m i := by
    filter_upwards [hk.eventually (eventually_gt_atTop 0),ht] with e he hte i
    obtain ⟨h1,h2,_⟩ := diagonalRoot_exact (k e) (p i) (q i) (t e) he (hP i) (hQ i) hte.1.le
    exact ⟨h1.le,h2⟩
  have nonnegD (j : J → ℝ) (hj : ∀ i, 0 ≤ j i) (z : Ω×Ω) : 0 ≤ diagonalDensity p q j z := by
    by_cases hz : z∈positiveClassBand (R:=R) μ ν
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      rw [diagonalDensity_inside_cell h p q j i z hi]
      exact div_nonneg (hj i) (mul_pos (hP i) (hQ i)).le
    · rw [diagonalDensity_outside_band h p q j z hz]
  have D0I : Integrable D₀ P := diagonalDensity_integrable h hR p q m hp hq hP hQ dm sm
  have B0I : Integrable B₀ P := Integrable.of_bound (residualDensity_measurable h hR p q m t₀).aestronglyMeasurable
    (1/t₀) (Eventually.of_forall fun z => by
      have hh := residualDensity_nonnegative_bounded p q m t₀ t0 hP hQ (fun i => ⟨dm i,le_rfl⟩) z
      simpa [B₀,Real.norm_eq_abs,abs_of_nonneg hh.1] using hh.2)
  have DD : Tendsto (fun e => ∫ z,|D e z-D₀ z| ∂P) l (𝓝 0) := by
    have hdL (z : Ω×Ω) : Tendsto (fun e => D e z) l (𝓝 (D₀ z)) := by
      by_cases hz : z∈positiveClassBand (R:=R) μ ν
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
        simp_rw [D,D₀,diagonalDensity_inside_cell h p q _ i z hi]
        exact (dLim i).div_const _
      · simp_rw [D,D₀,diagonalDensity_outside_band h p q _ z hz]
        exact tendsto_const_nhds
    have hiE : ∀ᶠ e in l, ∀ᵐ z ∂P, ‖|D e z-D₀ z|‖ ≤ D₀ z := hdE.mono fun e he =>
      Eventually.of_forall fun z => by
        have hn := nonnegD (d e) (fun i => (he i).1) z
        have hb := diagonalDensity_increasing h p q (d e) m hP hQ (fun i => (he i).2) z
        change ‖|D e z-D₀ z|‖ ≤ D₀ z
        rw [Real.norm_eq_abs,abs_abs,abs_of_nonpos (sub_nonpos.mpr hb)]
        change 0 ≤ D e z at hn
        linarith
    have hiM (e : E) : AEStronglyMeasurable (fun z => |D e z-D₀ z|) P := (continuous_abs.measurable.comp ((diagonalDensity_measurable h hR p q (d e)).sub
      (diagonalDensity_measurable h hR p q m))).aestronglyMeasurable
    have hlim (z : Ω×Ω) : Tendsto (fun e => |D e z-D₀ z|) l (𝓝 0) := by
      simpa only [Real.norm_eq_abs,sub_self,norm_zero] using
        ((hdL z).sub (tendsto_const_nhds (x:=D₀ z))).norm
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (μ:=P) (f:=fun _ => 0) D₀ (Eventually.of_forall hiM) hiE D0I (Eventually.of_forall hlim)
  have BB : Tendsto (fun e => ∫ z,|B e z-B₀ z| ∂P) l (𝓝 0) := by
    rcases t0.eq_or_lt with hz | hz
    · have hBz : B₀ = 0 := by funext z; simp [B₀,residualDensity,← hz]
      have hL : (fun e => ∫ z,|B e z-B₀ z| ∂P) =ᶠ[l] t := by
        filter_upwards [ht,hdE,hEq] with e he hd' heq
        have hdF (z : Ω×Ω) : 0 ≤ B e z :=
          (residualDensity_nonnegative_bounded p q (d e) (t e) he.1.le hP hQ hd' z).1
        simp_rw [hBz,Pi.zero_apply,sub_zero,abs_of_nonneg (hdF _)]
        exact residualDensity_integral h hR p q (d e) (t e) he.1.le hp hq hP hQ hd' heq
      rw [hz.symm] at tLim
      exact tLim.congr' hL.symm
    · have hT : ∀ᶠ e in l, t₀/2 < t e := tLim (Ioi_mem_nhds (by linarith))
      have hLim (z : Ω×Ω) : Tendsto (fun e => B e z) l (𝓝 (B₀ z)) := by
        let a := commonClassCode (R:=R) μ ν
        have hR (r : J → ℝ) (i : CellIndex R μ ν) :
            Tendsto (fun e => retainedRatio r (d e) i) l (𝓝 (retainedRatio r m i)) := by
          cases i with
          | none => exact tendsto_const_nhds
          | some i =>
            exact ((tendsto_const_nhds (x:=r i)).sub (dLim i)).div_const (r i)
        exact ((hR p (a z.1)).mul (hR q (a z.2))).div tLim hz.ne'
      have hL (z : Ω×Ω) : Tendsto (fun e => |B e z-B₀ z|) l (𝓝 0) := by
        simpa only [Real.norm_eq_abs,sub_self,norm_zero] using
          ((hLim z).sub (tendsto_const_nhds (x:=B₀ z))).norm
      let V := 2/t₀+1/t₀
      have hE : ∀ᶠ e in l, ∀ᵐ z ∂P, ‖|B e z-B₀ z|‖ ≤ V := by
        filter_upwards [ht,hdE,hT] with e he hd' hh
        refine Eventually.of_forall fun z => ?_
        have hB := residualDensity_nonnegative_bounded p q (d e) (t e) he.1.le hP hQ hd' z
        have hB0 := residualDensity_nonnegative_bounded p q m t₀ t0 hP hQ (fun i => ⟨dm i,le_rfl⟩) z
        have hpT : 1/t e ≤ 2/t₀ := by
          have h1 := div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < t₀/2) hh.le
          calc
            _ ≤ 1/(t₀/2) := h1
            _ = _ := by ring
        rw [Real.norm_eq_abs,abs_abs]
        exact (abs_sub (B e z) (B₀ z)).trans (by
          have hb1 : 0 ≤ B e z := hB.1
          have hb0 : 0 ≤ B₀ z := hB0.1
          rw [abs_of_nonneg hb1,abs_of_nonneg hb0]
          exact add_le_add (hB.2.trans hpT) hB0.2)
      have hm (e : E) : AEStronglyMeasurable (fun z => |B e z-B₀ z|) P := (continuous_abs.measurable.comp ((residualDensity_measurable h hR p q (d e) (t e)).sub
        (residualDensity_measurable h hR p q m t₀))).aestronglyMeasurable
      simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
        (μ:=P) (f:=fun _ => 0) (fun _ => V) (Eventually.of_forall hm) hE (integrable_const V) (Eventually.of_forall hL)
  refine ⟨?_,B0I.add D0I,fun z => add_nonneg
    (residualDensity_nonnegative_bounded p q m t₀ t0 hP hQ (fun i => ⟨dm i,le_rfl⟩) z).1
    (nonnegD m dm z)⟩
  have BDi : ∀ᶠ e in l, Integrable (B e) P ∧ Integrable (D e) P := by
    filter_upwards [ht,hdE] with e he hd'
    have hS : Summable (d e) := sm.of_nonneg_of_le (fun i => (hd' i).1) (fun i => (hd' i).2)
    refine ⟨?_,diagonalDensity_integrable h hR p q (d e) hp hq hP hQ (fun i => (hd' i).1) hS⟩
    refine Integrable.of_bound (residualDensity_measurable h hR p q (d e) (t e)).aestronglyMeasurable
      (1/t e) (Eventually.of_forall fun z => ?_)
    have hb := residualDensity_nonnegative_bounded p q (d e) (t e) he.1.le hP hQ hd' z
    simpa [B,Real.norm_eq_abs,abs_of_nonneg hb.1] using hb.2
  have hUp : ∀ᶠ e in l, (∫ z,|B e z+D e z-(B₀ z+D₀ z)| ∂P) ≤
      (∫ z,|B e z-B₀ z| ∂P)+(∫ z,|D e z-D₀ z| ∂P) := by
    filter_upwards [BDi] with e he
    have bI : Integrable (fun z => |B e z-B₀ z|) P := (he.1.sub B0I).abs
    have dI : Integrable (fun z => |D e z-D₀ z|) P := (he.2.sub D0I).abs
    rw [← integral_add bI dI]
    exact integral_mono (((he.1.add he.2).sub (B0I.add D0I)).abs) (bI.add dI)
      (fun z => by rw [show B e z+D e z-(B₀ z+D₀ z) = (B e z-B₀ z)+(D e z-D₀ z) by ring]; exact abs_add_le _ _)
  have hN : ∀ᶠ e in l, (0:ℝ) ≤ ∫ z,|B e z+D e z-(B₀ z+D₀ z)| ∂P :=
    Eventually.of_forall fun e => integral_nonneg fun _ => abs_nonneg _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [add_zero] using BB.add DD) hN hUp

#print axioms cold_density_total_L1
end ColdConvergence
section MeasureTV
variable {Z : Type*} [MeasurableSpace Z]

theorem withDensity_real_test_of_nonnegative_integrable {P : Measure Z} {f : Z → ℝ}
    (hf : Integrable f P) (hn : ∀ z, 0 ≤ f z) {S : Set Z} (hS : MeasurableSet S) :
    (P.withDensity (fun z => ENNReal.ofReal (f z))).real S = ∫ z in S, f z ∂P := by
  rw [Measure.real_def,withDensity_apply _ hS]
  have e := ofReal_integral_eq_lintegral_ofReal hf.restrict
    (Eventually.of_forall hn : ∀ᵐ z ∂P.restrict S, 0 ≤ f z)
  rw [← e,ENNReal.toReal_ofReal (integral_nonneg hn)]

theorem withDensity_event_variation_le_L1 {P : Measure Z} {f g : Z → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (fp : ∀ z, 0 ≤ f z) (gp : ∀ z, 0 ≤ g z)
    {S : Set Z} (hS : MeasurableSet S) :
    |(P.withDensity (fun z => ENNReal.ofReal (f z))).real S -
      (P.withDensity (fun z => ENNReal.ofReal (g z))).real S| ≤ ∫ z, |f z-g z| ∂P := by
  rw [withDensity_real_test_of_nonnegative_integrable hf fp hS,
    withDensity_real_test_of_nonnegative_integrable hg gp hS,
    ← integral_sub hf.restrict hg.restrict]
  refine (abs_integral_le_integral_abs).trans ?_
  exact setIntegral_le_integral ((hf.sub hg).abs) (Eventually.of_forall fun z => abs_nonneg _)

/-- This is convergence in TV, not merely convergence on each fixed event:
one deadline works simultaneously for all measurable events. -/
theorem density_L1_gives_uniform_event_variation {P : Measure Z}
    {E : Type*} {l : Filter E} (b : E → Z → ℝ) (b₀ : Z → ℝ)
    (hI : ∀ᶠ e in l, Integrable (b e) P) (hN : ∀ᶠ e in l, ∀ z, 0 ≤ b e z)
    (hI₀ : Integrable b₀ P) (hN₀ : ∀ z, 0 ≤ b₀ z)
    (hL : Tendsto (fun e => ∫ z, |b e z-b₀ z| ∂P) l (𝓝 0)) :
    ∀ δ > (0:ℝ), ∀ᶠ e in l, ∀ S : Set Z, MeasurableSet S →
      |(P.withDensity (fun z => ENNReal.ofReal (b e z))).real S -
        (P.withDensity (fun z => ENNReal.ofReal (b₀ z))).real S| < δ := by
  intro δ hδ
  have hh : ∀ᶠ e in l, (∫ z, |b e z-b₀ z| ∂P) < δ := hL (Iio_mem_nhds hδ)
  filter_upwards [hI,hN,hh] with e hI hN hδ S hS
  exact (withDensity_event_variation_le_L1 hI hI₀ hN hN₀ hS).trans_lt hδ

section
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem uniform_density_weak_limit_has_actual_marginals {E : Type*} {l : Filter E} [l.NeBot]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (b : E → A×B → ℝ) (b₀ : A×B → ℝ) (hN₀ : ∀ z, 0 ≤ b₀ z)
    (hI₀ : Integrable b₀ (μ.prod ν))
    (hP : ∀ᶠ e in l, ((μ.prod ν).withDensity (fun z => ENNReal.ofReal (b e z))).fst=μ ∧
      ((μ.prod ν).withDensity (fun z => ENNReal.ofReal (b e z))).snd=ν)
    (hUnif : ∀ δ > (0:ℝ), ∀ᶠ e in l, ∀ S : Set (A×B), MeasurableSet S →
      |((μ.prod ν).withDensity (fun z => ENNReal.ofReal (b e z))).real S -
        ((μ.prod ν).withDensity (fun z => ENNReal.ofReal (b₀ z))).real S|<δ) :
    let p₀ := (μ.prod ν).withDensity (fun z => ENNReal.ofReal (b₀ z))
    p₀.fst=μ ∧ p₀.snd=ν := by
  let P := μ.prod ν
  let p₀ := P.withDensity (fun z => ENNReal.ofReal (b₀ z))
  have p0F : IsFiniteMeasure p₀ := ⟨by
    change (P.withDensity (fun z => ENNReal.ofReal (b₀ z))) univ < ∞
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hI₀ (Eventually.of_forall hN₀)]
    exact ENNReal.ofReal_lt_top⟩
  have test (S : Set (A×B)) (hS : MeasurableSet S) (c : ℝ)
      (hE : ∀ᶠ e in l, ((μ.prod ν).withDensity (fun z => ENNReal.ofReal (b e z))).real S=c) :
      p₀.real S = c := by
    by_contra hn
    let δ := |c-p₀.real S|
    have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))
    have he : ∀ᶠ e in l, δ < δ := by
      filter_upwards [hUnif δ hδ,hE] with e ha hb
      have H := ha S hS
      rw [hb] at H
      exact H
    exact (lt_irrefl δ) (by obtain ⟨_,ht⟩ := he.exists; exact ht)
  constructor
  · ext S hS
    have hh := test (Prod.fst ⁻¹' S) (measurable_fst hS) (μ.real S) (hP.mono fun e he => by
      rw [Measure.real_def,← Measure.fst_apply hS,he.1,← Measure.real_def])
    change (p₀ (Prod.fst ⁻¹' S)).toReal = (μ S).toReal at hh
    rw [Measure.fst_apply hS]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hh
  · ext S hS
    have hh := test (Prod.snd ⁻¹' S) (measurable_snd hS) (ν.real S) (hP.mono fun e he => by
      rw [Measure.real_def,← Measure.snd_apply hS,he.2,← Measure.real_def])
    change (p₀ (Prod.snd ⁻¹' S)).toReal = (ν S).toReal at hh
    rw [Measure.snd_apply hS]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hh
end

#print axioms density_L1_gives_uniform_event_variation
#print axioms uniform_density_weak_limit_has_actual_marginals
end MeasureTV
section ColdPhysical
variable {R : Ω → Ω → Prop} {μ ν : Measure Ω}

theorem cold_physical_law_and_uniform_TV
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Type*} {l : Filter E} [l.IsCountablyGenerated] [l.NeBot]
    (k t : E → ℝ) (hk : Tendsto k l atTop) (ht : ∀ᶠ e in l, 0 < t e ∧ t e ≤ 1)
    (p q : SharedClass R μ ν → ℝ)
    (hp : ∀ i, p i = μ.real (sharedCell i)) (hq : ∀ i, q i = ν.real (sharedCell i))
    (hP : ∀ i, 0 < p i) (hQ : ∀ i, 0 < q i)
    (hEq : ∀ᶠ e in l, t e + (∑' i,diagonalRoot (k e) (p i) (q i) (t e))=1) :
    let P := μ.prod ν
    let m (i : SharedClass R μ ν) := min (p i) (q i)
    let t₀ := 1-(∑' i,m i)
    let b₀ (z : Ω×Ω) := residualDensity p q m t₀ z+diagonalDensity p q m z
    let π₀ := P.withDensity (fun z => ENNReal.ofReal (b₀ z))
    let b (e : E) := mainDensity (R:=R) (k e) (t e) p q
      (fun i => diagonalRoot (k e) (p i) (q i) (t e))
    let π (e : E) := P.withDensity (fun z => ENNReal.ofReal (b e z))
    π₀.fst=μ ∧ π₀.snd=ν ∧ π₀ ≪ P ∧
    (∀ δ > (0:ℝ), ∀ᶠ e in l, ∀ S : Set (Ω×Ω), MeasurableSet S → |(π e).real S-π₀.real S| < δ) ∧
    Tendsto (fun e => ∫ z,|b e z-b₀ z| ∂P) l (𝓝 0) := by
  let P := μ.prod ν
  let m (i : SharedClass R μ ν) := min (p i) (q i)
  let t₀ := 1-(∑' i,m i)
  let b₀ (z : Ω×Ω) := residualDensity p q m t₀ z+diagonalDensity p q m z
  let d (e : E) (i : SharedClass R μ ν) := diagonalRoot (k e) (p i) (q i) (t e)
  let b (e : E) := mainDensity (R:=R) (k e) (t e) p q (d e)
  let π (e : E) := P.withDensity (fun z => ENNReal.ofReal (b e z))
  let π₀ := P.withDensity (fun z => ENNReal.ofReal (b₀ z))
  obtain ⟨hL,hI₀,hN₀⟩ := cold_density_total_L1 h hR k t hk ht p q hp hq hP hQ hEq
  have hex : ∀ᶠ e in l, ∀ i, 0 ≤ d e i ∧ d e i < p i ∧ d e i < q i ∧
      t e*d e i=k e*(p i-d e i)*(q i-d e i) := by
    filter_upwards [hk.eventually (eventually_gt_atTop 0),ht] with e he hT i
    have hh := diagonalRoot_exact (k e) (p i) (q i) (t e) he (hP i) (hQ i) hT.1.le
    have hM := diagonalRoot_lt_min (k e) (p i) (q i) (t e) he (hP i) (hQ i) hT.1
    exact ⟨hh.1.le,hM.trans_le (min_le_left _ _),hM.trans_le (min_le_right _ _),hh.2.2⟩
  have hE : (fun e => ∫ z,|residualDensity p q (d e) (t e) z+diagonalDensity p q (d e) z-b₀ z| ∂P) =ᶠ[l]
      fun e => ∫ z,|b e z-b₀ z| ∂P := by
    filter_upwards [ht,hex] with e he hD
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      change |_| = |mainDensity (R:=R) (k e) (t e) p q (d e) z-b₀ z|
      rw [split_balanced_density h p q (d e) hP hQ (k e) (t e) he.1 (fun i => (hD i).2.2.2)]
  have hLT := hL.congr' hE
  have bData : ∀ᶠ e in l, Integrable (b e) P ∧ (∀ z, 0 ≤ b e z) ∧ (π e).fst=μ ∧ (π e).snd=ν := by
    filter_upwards [hk.eventually (eventually_gt_atTop 0),ht,hex,hEq] with e he hT hD hB
    have hpd (i : SharedClass R μ ν) : 0 ≤ d e i ∧ d e i < p i := ⟨(hD i).1,(hD i).2.1⟩
    have hqd (i : SharedClass R μ ν) : 0 ≤ d e i ∧ d e i < q i := ⟨(hD i).1,(hD i).2.2.1⟩
    have hb := mainDensity_bounded (k e) (t e) he.le hT.1 p q (d e) hP hQ hpd hqd
    have mB := mainDensity_measurable h hR (k e) (t e) p q (d e)
    have hc := scalar_balanced_density_is_physical h hR (k e) (t e) he.le hT.1 p q (d e) hp hq hP hQ hpd hqd
      (fun i => (hD i).2.2.2) hB
    refine ⟨Integrable.of_bound mB.aestronglyMeasurable ((1+k e)/t e) (Eventually.of_forall fun z => ?_),
      fun z => (hb z).1.le,hc.1,hc.2.1⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (hb z).1.le]
    exact (hb z).2
  have hU := density_L1_gives_uniform_event_variation b b₀ (bData.mono fun _ h => h.1)
    (bData.mono fun _ h => h.2.1) hI₀ hN₀ hLT
  obtain ⟨hX,hY⟩ := uniform_density_weak_limit_has_actual_marginals μ ν b b₀ hN₀ hI₀
    (bData.mono fun _ h => h.2.2) hU
  exact ⟨hX,hY,withDensity_absolutelyContinuous _ _,hU,hLT⟩

#print axioms cold_physical_law_and_uniform_TV
end ColdPhysical
end InvariantsUniversality.Transport.InvariantEntropy
