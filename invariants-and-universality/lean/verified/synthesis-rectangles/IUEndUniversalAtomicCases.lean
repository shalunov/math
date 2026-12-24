import IUEndUniversalPhysicalLimit

open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
noncomputable section
universe u v f o t

theorem endUniversal_atQuota_one (ε : unitInterval) : endUniversal_AtQuota ε 1 := by
  by_cases h : ε.val=0
  · simp [endUniversal_AtQuota,h]
  · rw [endUniversal_AtQuota,ite_eq_right h]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ε.property.2

theorem endUniversal_atQuota_mono (ε : unitInterval) {x y : ℝ≥0∞} (h : x≤y)
    (good : endUniversal_AtQuota ε x) : endUniversal_AtQuota ε y := by
  by_cases h0 : ε.val=0
  · rw [endUniversal_AtQuota,ite_eq_left h0] at good ⊢
    exact good.trans_le h
  · rw [endUniversal_AtQuota,ite_eq_right h0] at good ⊢
    exact good.trans h

/-- A single calibrated mixture works simultaneously. A class receives
the full budget if all phase points agree there, or at least its own
actual atom weight otherwise. -/
theorem endUniversal_atomic_joint_lower
    {X : Type f} [MeasurableSpace X] {Ω : Type o} [MeasurableSpace Ω] {J : Type v}
    (C : EndUniversalCalibration Ω) (K : J→Setoid X) (e : X→FairTape) (he : MeasurableEmbedding e)
    (mK : ∀ j,MeasurableSet {p : X×X | (K j).r p.1 p.2})
    (U : Set J) (ε : J→unitInterval) {P : Type t} (p : P→X) (idx : ℕ→P)
    (w : ℕ→ℝ≥0∞) (hw : (∑' n,w n)=1)
    (covers : ∀ i∈U,∀ a : P,
      (∀ n,(K i).r (p a) (p (idx n))) ∨
      ∃ n,idx n=a ∧ endUniversal_AtQuota (ε i) (w n)) :
    ∃ μ∈C.Q,∀ i∈U,∀ x,endUniversal_scaledQuota C.mass (ε i)
      (μ (endUniversal_classReadout C (K i) e (p x))) := by
  classical
  obtain ⟨μ,hμ,hs⟩ := endUniversal_calibrated_classMixture C K e he mK (p∘idx) w hw
  refine ⟨μ,hμ,fun i hi a=>?_⟩
  rw [hs]
  apply endUniversal_scaledQuota_of_quota C.positive C.finite
  rcases covers i hi a with h | ⟨n,eq,h⟩
  · have hsum : (∑' n,if (K i).r (p a) ((p∘idx) n) then w n else 0)=1 := by
      rw [← hw]
      apply tsum_congr
      intro n
      exact ite_eq_left (h n)
    rw [hsum]
    exact endUniversal_atQuota_one (ε i)
  · have le : w n ≤∑' k,if (K i).r (p a) ((p∘idx) k) then w k else 0 := by
      have hit := ENNReal.le_tsum (f:=fun k=>if (K i).r (p a) ((p∘idx) k) then w k else 0) n
      have hh : (K i).r (p a) ((p∘idx) n) := by simpa only [Function.comp_def,eq] using (K i).refl (p a)
      rwa [ite_eq_left hh] at hit
    exact endUniversal_atQuota_mono _ le h

def endUniversal_uniformWeights (M : ℕ) (n : ℕ) : ℝ≥0∞ :=
  if n<M then (M : ℝ≥0∞)⁻¹ else 0

theorem endUniversal_uniformWeights_sum {M : ℕ} (hm : 0<M) : (∑' n,endUniversal_uniformWeights M n)=1 := by
  rw [tsum_eq_sum (s:=Finset.range M)]
  · have eq : (∑ n ∈ Finset.range M,endUniversal_uniformWeights M n) =
        ∑ _n ∈ Finset.range M,(M : ℝ≥0∞)⁻¹ :=
      Finset.sum_congr rfl (fun n hn=>ite_eq_left (Finset.mem_range.1 hn))
    rw [eq,Finset.sum_const,Finset.card_range,_root_.nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast hm.ne') (ENNReal.natCast_ne_top M)
  · intro n hn
    exact ite_eq_right (fun h=>hn (Finset.mem_range.2 h))

/-- Exact positive threshold on finitely many phases, with a single
uniform mixture over them. Small cap cuts have already been combined
into one common prefix. -/
theorem endUniversal_finite_atomic_mixture
    {X : Type f} [MeasurableSpace X] {Ω : Type o} [MeasurableSpace Ω] {J : Type v}
    (C : EndUniversalCalibration Ω) (K : J→Setoid X) (e : X→FairTape) (he : MeasurableEmbedding e)
    (mK : ∀ j,MeasurableSet {p : X×X | (K j).r p.1 p.2})
    (U : Set J) (ε : J→unitInterval) {M : ℕ} (hm : 0<M) (p : Fin M→X)
    (low : ∀ i∈U,∀ m, endUniversal_NatCap (ε i)=some m → m<M → ∀ a b,(K i).r (p a) (p b)) :
    ∃ μ∈C.Q,∀ i∈U,∀ x,endUniversal_scaledQuota C.mass (ε i)
      (μ (endUniversal_classReadout C (K i) e (p x))) := by
  let idx (n : ℕ) : Fin M := if h : n<M then ⟨n,h⟩ else ⟨0,hm⟩
  apply endUniversal_atomic_joint_lower C K e he mK U ε p idx (endUniversal_uniformWeights M)
    (endUniversal_uniformWeights_sum hm)
  intro i hi a
  have eq : idx a.val=a := by simp [idx,a.isLt]
  have ww : endUniversal_uniformWeights M a.val=(M : ℝ≥0∞)⁻¹ := ite_eq_left a.isLt
  by_cases z : (ε i).val=0
  · right
    refine ⟨a.val,eq,?_⟩
    rw [endUniversal_AtQuota,ite_eq_left z,ww]
    exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top M)
  · let m := Nat.floor (1/(ε i).val)
    have cap : endUniversal_NatCap (ε i)=some m := by simp [endUniversal_NatCap,z,m]
    by_cases ho : m<M
    · exact Or.inl (fun n=>low i hi m cap ho a (idx n))
    · right
      refine ⟨a.val,eq,?_⟩
      rw [endUniversal_AtQuota,ite_eq_right z,ww]
      exact endUniversal_quota_bound_of_cap (ε i) cap hm (le_of_not_gt ho)

/-- The countable successor-height endpoint only needs a positive atom
for each phase: every index with a positive numerical quota sees the
same old prefix on the entire phase list. -/
theorem endUniversal_countable_atomic_mixture
    {X : Type f} [MeasurableSpace X] {Ω : Type o} [MeasurableSpace Ω] {J : Type v}
    (C : EndUniversalCalibration Ω) (K : J→Setoid X) (e : X→FairTape) (he : MeasurableEmbedding e)
    (mK : ∀ j,MeasurableSet {p : X×X | (K j).r p.1 p.2})
    (U : Set J) (ε : J→unitInterval) (p : ℕ→X)
    (low : ∀ i∈U,(ε i).val≠0 → ∀ a b,(K i).r (p a) (p b)) :
    ∃ μ∈C.Q,∀ i∈U,∀ x,endUniversal_scaledQuota C.mass (ε i)
      (μ (endUniversal_classReadout C (K i) e (p x))) := by
  apply endUniversal_atomic_joint_lower C K e he mK U ε p id endUniversal_denseWeight endUniversal_denseWeight_sum
  intro i hi a
  by_cases z : (ε i).val=0
  · right
    refine ⟨a,rfl,?_⟩
    rw [endUniversal_AtQuota,ite_eq_left z]
    exact endUniversal_denseWeight_pos a
  · exact Or.inl (fun n=>low i hi z a n)

/-- For a proper fixed prefix the original diagram interval furnishes
arbitrarily many distinct actual full classes, in one common prefix. -/
theorem endUniversal_BorelCantor_in_one_prefix
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (M : InstantiatedPrintedIntervalTheorem a)
    (γ : Ordinal.{u}) (hγ : γ<a) :
    ∃ (center : ActualDiagram M) (f : FairTape→ActualDiagram M),Measurable f ∧
      (∀ x y,ActualPrefix M a (f x) (f y)↔x=y) ∧ ∀ x,ActualPrefix M γ center (f x) := by
  obtain ⟨center,h⟩ := (actualClassMaximum hc M γ a le_rfl).2
  have hD : 0<Chapter1.tail a γ := pos_iff_ne_zero.2 (Ordinal.sub_ne_zero_iff_lt.mpr hγ)
  have ha : Chapter1.tail a γ≤a := Ordinal.sub_le_self _ _
  have v : Chapter1.Reduces (FS M.L 0).rel (IntervalCode M.L (Chapter1.tail a γ)).rel := by
    rw [IntervalCode,ite_eq_right hD.ne']
    exact fsMono M.L _ (countableOrdinalDown hc ha) 0 zero_le
  have r := v.trans h
  rw [fs_zero] at r
  obtain ⟨f,mf,hf⟩ := r
  exact ⟨center,fun x=>(f x).val,measurable_subtype_coe.comp mf,fun x y=>(hf x y).symm,fun x=>(f x).property⟩

#print axioms endUniversal_finite_atomic_mixture
#print axioms endUniversal_countable_atomic_mixture
#print axioms endUniversal_BorelCantor_in_one_prefix
end
end InvariantsUniversality.Chapter18
