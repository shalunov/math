import IUPrimeExtensionProbabilityBase
import Mathlib.MeasureTheory.Measure.ContinuousPreimage

open Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped Classical ENNReal symmDiff

namespace InvariantsUniversality.PrimeExtension

noncomputable section
variable {Y : Type*} [MeasurableSpace Y] {f : Cantor → Y}

private def reg (f : Cantor → Y) (B : Set (Y × Y)) : Prop :=
  MeasurableSet B ∧ ∀ t, Tendsto (fun s =>
    fairPair.real (resampleEvent f B s ∆ resampleEvent f B t)) (𝓝 t) (𝓝 0)

private theorem reg.compl {B : Set (Y × Y)} (h : reg f B) : reg f Bᶜ := by
  refine ⟨h.1.compl, fun t => ?_⟩
  simpa only [resampleEvent,preimage_compl,compl_symmDiff_compl] using h.2 t

private theorem reg.union {B D : Set (Y × Y)} (h : reg f B) (k : reg f D) :
    reg f (B ∪ D) := by
  refine ⟨h.1.union k.1,fun t => ?_⟩
  have ht := (h.2 t).add (k.2 t)
  rw [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · exact fun s => measureReal_nonneg
  intro s
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  simp only [resampleEvent,preimage_union,Set.symmDiff_def]
  grind

private theorem reg.inter {B D : Set (Y × Y)} (h : reg f B) (k : reg f D) :
    reg f (B ∩ D) := by
  simpa only [compl_union,compl_compl] using (h.compl.union k.compl).compl

private theorem reg_rect (hf : Measurable f) {A B : Set Y}
    (ha : MeasurableSet A) (hb : MeasurableSet B) : reg f (A ×ˢ B) := by
  let T : Cantor → C(CantorPair,Cantor) :=
    fun t => ⟨fun p => shiftResampling t p.1 p.2,continuous_fixed_shiftResampling t⟩
  have c : Continuous T :=
    ContinuousMap.continuous_of_continuous_uncurry T continuous_shiftResampling
  have mp (t : Cantor) : MeasurePreserving (T t) fairPair JPCube.fairHaar := by
    refine ⟨(T t).continuous.measurable,?_⟩
    ext D hD
    rw [Measure.map_apply (T t).continuous.measurable hD]
    exact fairPair_resample_fixed_marginal t hD
  refine ⟨ha.prod hb,fun t => ?_⟩
  have d := tendsto_measure_symmDiff_preimage_nhds_zero (c.tendsto t)
    (.of_forall mp) (mp t) (hf hb).nullMeasurableSet (measure_ne_top _ _)
  have e := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp d
  rw [ENNReal.toReal_zero] at e
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
  · exact fun s => measureReal_nonneg
  intro s
  have eq (a : Cantor) : resampleEvent f (A ×ˢ B) a =
      (Prod.snd ⁻¹' (f ⁻¹' A)) ∩ (T a ⁻¹' (f ⁻¹' B)) := rfl
  simp only [eq,← Set.inter_symmDiff_distrib_left]
  exact measureReal_mono inter_subset_right

/-- An additive presentation with the open leaves expanded into the
countable rectangle basis. The leaves vary continuously in measure. -/
private inductive Rk (f : Cantor → Y) : Ordinal.{0} → Set (Y × Y) → Prop
  | basic (a) (A : ℕ → Set (Y × Y)) (h : ∀ i, reg f (A i)) : Rk f a (⋃ i, A i)
  | many (a) (b : ℕ → Ordinal.{0}) (A : ℕ → Set (Y × Y)) (hb : ∀ i, 1 ≤ b i)
      (hl : ∀ i, b i < a) (h : ∀ i, Rk f (b i) (A i)) : Rk f a (⋃ i, (A i)ᶜ)

variable {a : Ordinal.{0}} {B D : Set (Y × Y)}

private theorem asRk [TopologicalSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    (hf : Measurable f) (h : PrimeSigma a B) : Rk f a B := by
  induction h with
  | countableUnion a b A hb hl _ ih => exact .many a b A hb hl ih
  | openSet a U hu =>
    let P := countableBasis Y
    let _ : Countable P := (countable_countableBasis Y).to_subtype
    have b := isBasis_countableBasis Y
    have ne : Nonempty P := by
      obtain ⟨V,hV,_,_⟩ := b.exists_subset_of_mem_open (mem_univ (f (fun _ => false))) isOpen_univ
      exact ⟨⟨V,hV⟩⟩
    obtain ⟨e,he⟩ := exists_surjective_nat (P × P)
    let R (n : ℕ) := (e n).1.val ×ˢ (e n).2.val
    let A (n : ℕ) := if R n ⊆ U then R n else ∅
    have eq : U = ⋃ n, A n := by
      ext p
      rw [mem_iUnion]
      constructor
      · intro hp
        obtain ⟨S,T,hs,ht,hx,hy,hsub⟩ := isOpen_prod_iff.mp hu _ _ hp
        obtain ⟨V,hV,hv,sv⟩ := b.exists_subset_of_mem_open hx hs
        obtain ⟨W,hW,hw,sw⟩ := b.exists_subset_of_mem_open hy ht
        obtain ⟨n,hn⟩ := he (⟨V,hV⟩,⟨W,hW⟩)
        have hn' : R n = V ×ˢ W := by simp only [R,hn]
        refine ⟨n,?_⟩
        have sub : R n ⊆ U := hn' ▸ (Set.prod_mono sv sw).trans hsub
        rw [show A n = R n from ite_eq_left sub,hn']
        exact ⟨hv,hw⟩
      · rintro ⟨n,hn⟩
        unfold A at hn
        split at hn
        · exact ‹R n ⊆ U› hn
        · exact hn.elim
    rw [eq]
    apply Rk.basic
    intro n
    unfold A
    split
    · exact reg_rect hf (b.isOpen (e n).1.property).measurableSet
        (b.isOpen (e n).2.property).measurableSet
    · exact ⟨MeasurableSet.empty,fun t => by simp [resampleEvent]⟩

private theorem Rk.mono {c : Ordinal.{0}} (h : Rk f a B) (le : a ≤ c) : Rk f c B := by
  cases h with
  | basic _ A h => exact .basic c A h
  | many _ b A hb hl h => exact .many c b A hb (fun i => (hl i).trans_le le) h

private theorem Rk.meas (h : Rk f a B) : MeasurableSet B := by
  induction h with
  | basic _ A h => exact MeasurableSet.iUnion fun i => (h i).1
  | many _ _ _ _ _ _ ih => exact MeasurableSet.iUnion fun i => (ih i).compl

private theorem Rk.lower (h : Rk f a B) (ha : 1 < a) :
    ∃ (b : ℕ → Ordinal.{0}) (A : ℕ → Set (Y × Y)), (∀ i, 1 ≤ b i) ∧
      (∀ i, b i < a) ∧ (∀ i, Rk f (b i) (A i)) ∧ B = ⋃ i, (A i)ᶜ := by
  cases h with
  | many _ b A hb hl h => exact ⟨b,A,hb,hl,h,rfl⟩
  | basic a A h =>
    refine ⟨fun _ => 1,fun i => (A i)ᶜ,fun _ => le_rfl,fun _ => ha,fun i => ?_,by simp⟩
    simpa only [iUnion_const] using Rk.basic 1 (fun _ => (A i)ᶜ) (fun _ => (h i).compl)

private theorem Rk.small (h : Rk f a B) (ha : ¬ 1 < a) :
    ∃ A : ℕ → Set (Y × Y), (∀ i, reg f (A i)) ∧ B = ⋃ i,A i := by
  cases h with
  | many _ b A hb hl h => exact (ha ((hb 0).trans_lt (hl 0))).elim
  | basic a A h => exact ⟨A,h,rfl⟩

private theorem Rk.union (h : Rk f a B) (k : Rk f a D) : Rk f a (B ∪ D) := by
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ ⊕ ℕ)
  by_cases ha : 1 < a
  · obtain ⟨b,S,hb,bl,hS,rfl⟩ := h.lower ha
    obtain ⟨c,T,hc,cl,hT,rfl⟩ := k.lower ha
    let d := Sum.elim b c
    let A := Sum.elim S T
    have hd : ∀ i, 1 ≤ d i := by rintro (i|i); exact hb i; exact hc i
    have dl : ∀ i, d i < a := by rintro (i|i); exact bl i; exact cl i
    have hh : ∀ i, Rk f (d i) (A i) := by rintro (i|i); exact hS i; exact hT i
    have eq : (⋃ i, (S i)ᶜ) ∪ (⋃ i, (T i)ᶜ) = ⋃ n, (A (e n))ᶜ := by
      ext p
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro (⟨i,hi⟩|⟨i,hi⟩)
        · obtain ⟨n,hn⟩ := he (.inl i)
          exact ⟨n,by rw [hn]; exact hi⟩
        · obtain ⟨n,hn⟩ := he (.inr i)
          exact ⟨n,by rw [hn]; exact hi⟩
      · rintro ⟨n,hn⟩
        cases heq : e n with
        | inl i => rw [heq] at hn; exact Or.inl ⟨i,hn⟩
        | inr i => rw [heq] at hn; exact Or.inr ⟨i,hn⟩
    rw [eq]
    exact .many a (fun n => d (e n)) (fun n => A (e n)) (fun _ => hd _) (fun _ => dl _)
      (fun _ => hh _)
  · obtain ⟨S,hS,rfl⟩ := h.small ha
    obtain ⟨T,hT,rfl⟩ := k.small ha
    rw [← iUnion_union_distrib]
    exact .basic a _ (fun i => (hS i).union (hT i))

private theorem Rk.inter (h : Rk f a B) (k : Rk f a D) : Rk f a (B ∩ D) := by
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ × ℕ)
  have eq (S T : ℕ → Set (Y × Y)) :
      (⋃ i,S i) ∩ (⋃ j,T j) = ⋃ n,S (e n).1 ∩ T (e n).2 := by
    ext p
    simp only [mem_inter_iff,mem_iUnion]
    constructor
    · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
      obtain ⟨n,hn⟩ := he (i,j)
      exact ⟨n,by rw [hn]; exact ⟨hi,hj⟩⟩
    · rintro ⟨n,hn,hm⟩
      exact ⟨⟨_,hn⟩,⟨_,hm⟩⟩
  by_cases ha : 1 < a
  · obtain ⟨b,S,hb,bl,hS,rfl⟩ := h.lower ha
    obtain ⟨c,T,hc,cl,hT,rfl⟩ := k.lower ha
    rw [eq]
    simp only [← compl_union]
    exact .many a (fun n => max (b (e n).1) (c (e n).2))
      (fun n => S (e n).1 ∪ T (e n).2)
      (fun _ => (hb _).trans (le_max_left _ _))
      (fun _ => max_lt (bl _) (cl _))
      (fun n => ((hS _).mono (le_max_left _ _)).union ((hT _).mono (le_max_right _ _)))
  · obtain ⟨S,hS,rfl⟩ := h.small ha
    obtain ⟨T,hT,rfl⟩ := k.small ha
    rw [eq]
    exact .basic a _ (fun n => (hS _).inter (hT _))

private def partialU (A : ℕ → Set (Y × Y)) : ℕ → Set (Y × Y)
  | 0 => A 0
  | n+1 => partialU A n ∪ A (n+1)

omit [MeasurableSpace Y] in
private theorem more_union (f : Cantor → Y) (A : ℕ → Set (Y × Y)) (q : ℝ) :
    measureMore f (⋃ i,A i) q = ⋃ n, measureMore f (partialU A n) q := by
  have mon : Monotone (partialU A) :=
    monotone_nat_of_le_succ fun _ => subset_union_left
  have eq : (⋃ i,A i) = ⋃ n,partialU A n := by
    apply Subset.antisymm
    · apply iUnion_subset
      intro i
      apply Subset.trans _ (subset_iUnion (partialU A) i)
      cases i
      · exact Subset.rfl
      · exact subset_union_right
    · apply iUnion_subset
      intro n
      induction n with
      | zero => exact subset_iUnion A 0
      | succ n ih => exact union_subset ih (subset_iUnion A _)
  rw [eq]
  ext t
  rw [mem_iUnion]
  let E (n) := resampleEvent f (partialU A n) t
  have em : Monotone E := fun _ _ h => preimage_mono (mon h)
  have lim := tendsto_measure_iUnion_atTop (μ := fairPair) em
  have hr := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim
  change q < fairPair.real (resampleRead f t ⁻¹' ⋃ n,partialU A n) ↔
    ∃ n, q < fairPair.real (E n)
  rw [preimage_iUnion]
  constructor
  · intro hq
    exact (hr.eventually (lt_mem_nhds hq)).exists
  · rintro ⟨n,hn⟩
    exact hn.trans_le (measureReal_mono (subset_iUnion E n))

private theorem reg_open (hf : Measurable f) (h : reg f B) (q : ℝ) :
    IsOpen (measureMore f B q) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  change q < fairPair.real (resampleEvent f B t) at ht
  have ms a := (resampleEvent_borel hf h.1 a).nullMeasurableSet (μ := fairPair)
  filter_upwards [(h.2 t).eventually (gt_mem_nhds (sub_pos.mpr ht))] with a ha
  have v := (abs_measureReal_sub_le_measureReal_symmDiff (ms a) (ms t)).trans_lt ha
  change q < fairPair.real (resampleEvent f B a)
  linarith [(abs_lt.mp v).1]

private theorem resample_complement (hf : Measurable f) (h : MeasurableSet B) (t : Cantor) :
    fairPair.real (resampleEvent f B t) + fairPair.real (resampleEvent f Bᶜ t) = 1 := by
  have m := measureReal_add_measureReal_compl (μ := fairPair) (resampleEvent_borel hf h t)
  rw [probReal_univ] at m
  exact m

private theorem Rk.more (hf : Measurable f) (h : Rk f a B) (q : ℝ) :
    PrimeSigma a (measureMore f B q) := by
  induction a using WellFoundedLT.induction generalizing B q with
  | ind a ih =>
    by_cases ha : 1 < a
    · obtain ⟨b,A,hb,bl,hA,rfl⟩ := h.lower ha
      let U := partialU (fun n => (A n)ᶜ)
      have low : ∀ n, ∃ c, 1 ≤ c ∧ c < a ∧ Rk f c (U n)ᶜ := by
        intro n
        induction n with
        | zero =>
          refine ⟨b 0,hb 0,bl 0,?_⟩
          simpa only [U,partialU,compl_compl] using hA 0
        | succ n hn =>
          obtain ⟨c,hc,cl,hC⟩ := hn
          refine ⟨max c (b (n+1)),hc.trans (le_max_left _ _),max_lt cl (bl _),?_⟩
          change Rk f _ (U n ∪ (A (n+1))ᶜ)ᶜ
          rw [compl_union,compl_compl]
          exact (hC.mono (le_max_left _ _)).inter ((hA _).mono (le_max_right _ _))
      choose c hc cl hcU using low
      let R := {r : ℚ // (r : ℝ) < 1-q}
      obtain ⟨r,_,hr⟩ := exists_rat_btwn (sub_lt_self (1-q) zero_lt_one)
      let _ : Nonempty R := ⟨⟨r,hr⟩⟩
      obtain ⟨e,he⟩ := exists_surjective_nat (ℕ × R)
      let V (n : ℕ) (r : R) := measureMore f (U n)ᶜ r.val
      have eq : (⋃ i,measureMore f (U i) q) = ⋃ j,(V (e j).1 (e j).2)ᶜ := by
        ext t
        simp only [mem_iUnion]
        have m (n : ℕ) := resample_complement hf (hcU n).meas.of_compl t
        constructor
        · rintro ⟨i,hi⟩
          change q < fairPair.real (resampleEvent f (U i) t) at hi
          have hlt : fairPair.real (resampleEvent f (U i)ᶜ t) < 1-q := by linarith [m i]
          obtain ⟨p,hp,hpq⟩ := exists_rat_btwn hlt
          obtain ⟨j,hj⟩ := he (i,⟨p,hpq⟩)
          refine ⟨j,?_⟩
          rw [hj]
          exact not_lt.mpr hp.le
        · rintro ⟨j,hj⟩
          let i := (e j).1
          let p := (e j).2
          change ¬ (p.val : ℝ) < fairPair.real (resampleEvent f (U i)ᶜ t) at hj
          have hlt : fairPair.real (resampleEvent f (U i)ᶜ t) < 1-q :=
            (le_of_not_gt hj).trans_lt p.property
          refine ⟨i,?_⟩
          change q < fairPair.real (resampleEvent f (U i) t)
          linarith [m i]
      rw [more_union,eq]
      exact PrimeSigma.countableUnion a (fun j => c (e j).1)
        (fun j => V (e j).1 (e j).2) (fun _ => hc _) (fun _ => cl _)
        (fun j => ih _ (cl _) (hcU (e j).1) _)
    · obtain ⟨A,hA,rfl⟩ := h.small ha
      have gr (n : ℕ) : reg f (partialU A n) := by
        induction n with
        | zero => exact hA 0
        | succ n ih => exact ih.union (hA _)
      rw [more_union]
      exact .openSet _ _ (isOpen_iUnion fun n => reg_open hf (gr n) q)

variable [TopologicalSpace Y] [SecondCountableTopology Y] [BorelSpace Y]

/-- Least Supports, probability rank test. Strict lower probability
bounds preserve every additive rank of the comparison event. -/
theorem measureMore_preserves_rank (hf : Measurable f) (hB : PrimeSigma a B) (q : ℝ) :
    PrimeSigma a (measureMore f B q) :=
  (asRk hf hB).more hf q

/-- The weak lower bound is the dual test on the complementary event. -/
theorem measureAtLeast_preserves_rank (hf : Measurable f) (hB : PrimePi a B) (q : ℝ) :
    PrimePi a (measureAtLeast f B q) := by
  have eq : (measureAtLeast f B q)ᶜ = measureMore f Bᶜ (1-q) := by
    ext t
    change (¬ q ≤ fairPair.real (resampleEvent f B t)) ↔
      1-q < fairPair.real (resampleEvent f Bᶜ t)
    rw [not_le]
    constructor <;> intro h <;> linarith [resample_complement hf hB.measurableSet t]
  rw [PrimePi,eq]
  exact measureMore_preserves_rank hf hB _

theorem measureFull_preserves_rank (hf : Measurable f) (hB : PrimePi a B) :
    PrimePi a (measureAtLeast f B 1) :=
  measureAtLeast_preserves_rank hf hB 1

theorem primeCompose_Haar_constancy {F : Y → Y → Prop}
    (mF : PrimePi a {p : Y × Y | F p.1 p.2})
    (hF : Equivalence F) (hf : Measurable f) {I J : BitIdeal ℕ}
    (hI : ∀ T : BitIdeal ℕ,T.Proper → I.sets ⊆ T.sets → ¬ PrimePi a T.codes)
    (hHom : ∀ x y,(primeCompose I J).Rel x y → F (f x) (f y)) :
    ∃ y : Y,∀ᵐ x ∂JPCube.fairHaar,F (f x) y := by
  apply full_measure_class_from_allShifts hf mF.measurableSet
  apply no_proper_extension_means_all_shifts hI hHom
  rw [measureIdeal_codes_exact hF mF.measurableSet hf]
  exact measureFull_preserves_rank hf mF

#print axioms measureMore_preserves_rank
#print axioms measureAtLeast_preserves_rank
#print axioms measureFull_preserves_rank
#print axioms primeCompose_Haar_constancy

end
end InvariantsUniversality.PrimeExtension
