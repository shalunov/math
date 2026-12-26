import IUApprox1075

/-! Conull hyperfiniteness for a countable discrete Følner group on a standard
Borel space. No freeness, invariance or quasi-invariance of the target law is required. -/
namespace IU1075.CFW
open MeasureTheory Filter Set MulAction
open scoped Classical ENNReal
variable {A X : Type} [Group A] [Countable A] [MulAction A X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul A X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem eventual_maps (amen : Amenable A) :
    ∃ s : ℕ → X → X, (∀ n, Admissible A (s n)) ∧
      ∀ᵐ x ∂μ, ∀ g : A, ∀ᶠ n in atTop, s n x = s n (g • x) := by
  obtain ⟨a,ha⟩ := exists_surjective_nat A
  let E (n : ℕ) := (Finset.range n).image a
  choose s hs using fun n => approximate μ amen (E n) ((2:ℝ)⁻¹ ^ n) (by positivity)
  let B (n : ℕ) := ⋃ g ∈ E n, {x | s n x ≠ s n (g • x)}
  have bd (n : ℕ) : μ (B n) ≤ (2:ℝ≥0∞)⁻¹ ^ n := by
    have h : μ.real (B n) ≤ (2:ℝ)⁻¹ ^ n :=
      (measureReal_biUnion_finset_le (E n) (fun g => {x | s n x ≠ s n (g • x)})).trans
        (hs n).2.le
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ 2⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal h
  have summ : (∑' n, μ (B n)) ≠ ∞ :=
    ne_of_lt ((ENNReal.tsum_le_tsum bd).trans_lt (by rw [ENNReal.tsum_geometric_two]; simp))
  refine ⟨s,fun n => (hs n).1,(ae_eventually_notMem summ).mono ?_⟩
  intro x hx g
  obtain ⟨i,rfl⟩ := ha g
  filter_upwards [hx,eventually_gt_atTop i] with n hn hi
  by_contra ne
  exact hn (mem_iUnion₂.mpr ⟨a i,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩,ne⟩)

/-- The relations have support precisely S. Each is a finite-class Borel
equivalence on S. Their increasing union is exactly the restricted orbit relation. -/
theorem hyperfinite (amen : Amenable A) :
    ∃ S : Set X, MeasurableSet S ∧ (∀ᵐ x ∂μ, x ∈ S) ∧ (∀ g : A, ∀ x ∈ S, g • x ∈ S) ∧
    ∃ R : ℕ → X → X → Prop,
      (∀ n, MeasurableSet {p : X × X | R n p.1 p.2}) ∧
      (∀ n x, R n x x ↔ x ∈ S) ∧
      (∀ n x y, R n x y → R n y x) ∧
      (∀ n x y z, R n x y → R n y z → R n x z) ∧
      (∀ n x, {y | R n x y}.Finite) ∧
      (∀ n x y, R n x y → R (n+1) x y) ∧
      ∀ x y, (∃ n, R n x y) ↔ x ∈ S ∧ y ∈ S ∧ y ∈ orbit A x := by
  obtain ⟨s,hs,ha⟩ := eventual_maps μ amen
  let S := {x : X | ∀ g : A, ∀ᶠ n in atTop, s n x = s n (g • x)}
  have mS : MeasurableSet S := by
    simp only [S, eventually_atTop]
    exact (Measurable.forall fun g => Measurable.exists fun _ => Measurable.forall fun n =>
      measurable_const.imp ((hs n).1.eq ((hs n).1.comp (measurable_id.const_smul g)))).setOf
  let R (n : ℕ) (x y : X) := x ∈ S ∧ y ∈ S ∧ ∀ k ≥ n, s k x = s k y
  refine ⟨S,mS,ha,?_,R,?_,?_,?_,?_,?_,?_,?_⟩
  · intro g x hx h
    filter_upwards [hx g,hx (h*g)] with i e e'
    rw [mul_smul] at e'
    exact e.symm.trans e'
  · intro n
    exact (mS.preimage measurable_fst).inter ((mS.preimage measurable_snd).inter
      (Measurable.forall fun k => measurable_const.imp
        (((hs k).1.comp measurable_fst).eq ((hs k).1.comp measurable_snd))).setOf)
  · intro n x
    exact ⟨fun h => h.1,fun h => ⟨h,h,fun _ _ => rfl⟩⟩
  · exact fun _ _ _ h => ⟨h.2.1,h.1,fun k hk => (h.2.2 k hk).symm⟩
  · exact fun _ _ _ _ h t => ⟨h.1,t.2.1,fun k hk => (h.2.2 k hk).trans (t.2.2 k hk)⟩
  · exact fun n x => ((hs n).2.1 (s n x)).subset fun y hy => (hy.2.2 n le_rfl).symm
  · exact fun _ _ _ h => ⟨h.1,h.2.1,fun k hk => h.2.2 k (by omega)⟩
  · intro x y
    constructor
    · rintro ⟨n,hx,hy,h⟩
      have ex : (orbitRel A X) (s n x) x := (hs n).2.2 x
      have ey : (orbitRel A X) (s n y) y := (hs n).2.2 y
      rw [h n le_rfl] at ex
      exact ⟨hx,hy,(orbitRel A X).iseqv.trans ((orbitRel A X).iseqv.symm ey) ex⟩
    · rintro ⟨hx,hy,h⟩
      obtain ⟨g,rfl⟩ := mem_orbit_iff.mp h
      obtain ⟨n,hn⟩ := eventually_atTop.mp (hx g)
      exact ⟨n,hx,hy,hn⟩

end IU1075.CFW
