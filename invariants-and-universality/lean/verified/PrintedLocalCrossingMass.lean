module
public import SharpRepairBound
public import AnalyticHull
public import PrintedLocalSpatialCharts
public import SimultaneousLocalTransfer
import all SimultaneousLocalTransfer
import all SharpRepairPhysicalAccount
import all SharpRepairFrontierMaps
public import OddOrbitCountableBoth
import all OddOrbitCountableBoth
import all PrintedLocalSpatialCharts
public section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology symmDiff
open InvariantsUniversality.Transport.SharpRepair
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.HKLColoring

namespace InvariantsUniversality.Transport.SigmaCuts

private def oldSlot {X : Type*} (x : X) : X×Bool := (x,false)

private theorem oldSlot_embedding {X : Type*} [MeasurableSpace X] :
    MeasurableEmbedding (oldSlot : X → X×Bool) := by
  refine ⟨fun _ _ h => congrArg Prod.fst h,measurable_id.prodMk measurable_const,fun S m => ?_⟩
  have e : oldSlot '' S = S ×ˢ {false} := by
    ext ⟨x,b⟩
    constructor
    · rintro ⟨z,hz,he⟩
      exact ⟨(congrArg Prod.fst he) ▸ hz,(congrArg Prod.snd he).symm⟩
    · rintro ⟨hx,hb⟩
      exact ⟨x,hx,Prod.ext rfl hb.symm⟩
  rw [e]
  exact m.prod (measurableSet_singleton _)

private noncomputable def paddedLaw {X : Type*} [MeasurableSpace X]
    (x₀ : X) (μ : Measure X) (a : ℝ≥0∞) : Measure (X×Bool) :=
  ((a⁻¹ • μ).map (oldSlot : X→X×Bool)) +
    ((1-a⁻¹*μ univ):ℝ≥0∞) • Measure.dirac (x₀,true)

private theorem paddedLaw_probability {X : Type*} [MeasurableSpace X]
    (x₀ : X) (μ : Measure X) {a : ℝ≥0∞} (a0 : a≠0) (aT : a≠∞) (h : μ univ≤a) :
    IsProbabilityMeasure (paddedLaw x₀ μ a) := by
  refine ⟨?_⟩
  have he : a⁻¹*μ univ ≤ 1 := (ENNReal.inv_mul_le_iff a0 aT).2 (by simpa using h)
  rw [paddedLaw,Measure.add_apply,Measure.map_apply oldSlot_embedding.measurable MeasurableSet.univ,preimage_univ,
    Measure.smul_apply,Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [indicator_of_mem (mem_univ _),Pi.one_apply,smul_eq_mul,mul_one,add_tsub_cancel_of_le he]

private theorem paddedLaw_on_range {X : Type*} [MeasurableSpace X]
    (x₀ : X) (μ : Measure X) (a : ℝ≥0∞) :
    (paddedLaw x₀ μ a).restrict (range (oldSlot : X→X×Bool)) =
      (a⁻¹ • μ).map (oldSlot : X→X×Bool) := by
  let i : X → X×Bool := oldSlot
  have mi : MeasurableEmbedding i := oldSlot_embedding
  rw [paddedLaw,Measure.restrict_add,Measure.restrict_smul]
  have hM : ((a⁻¹ • μ).map i).restrict (range i)=(a⁻¹ • μ).map i :=
    Measure.restrict_eq_self_of_ae_mem (mi.ae_map_iff.2 (ae_of_all _ (mem_range_self)))
  have hD : (Measure.dirac (x₀,true)).restrict (range i)=0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [Measure.restrict_apply_univ,Measure.dirac_apply' _ mi.measurableSet_range,
      indicator_of_notMem (by simp [i,oldSlot])]
  rw [hM,hD,smul_zero,add_zero]

private theorem paddedLaw_lower_on_image {X : Type*} [MeasurableSpace X]
    (x₀ : X) (μ : Measure X) (a : ℝ≥0∞) (S : Set (X×Bool)) :
    a⁻¹*μ (oldSlot ⁻¹' S) ≤ paddedLaw x₀ μ a S := by
  rw [paddedLaw,Measure.add_apply,(oldSlot_embedding (X:=X)).map_apply,Measure.smul_apply]
  exact le_self_add

/-- True pointwise strip costs for arbitrary finite, possibly unequal
physical marginal budgets. The two added atoms are never legal edges;
their mass only permits the existing probability-price theorem. -/
theorem pointwise_finite_budget_strips {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S : Set (X×Y)) (hS : AnalyticSet S) (v : ℝ≥0∞) (hv : v ≠ ∞)
    (hUpper : ∀ (p : Measure (X×Y)) [IsFiniteMeasure p],
      p.fst ≤ μ → p.snd ≤ ν → (∀ᵐ z ∂p, z ∈ S) → p univ ≤ v) :
    ∃ A : Set X, ∃ B : Set Y, MeasurableSet A ∧ MeasurableSet B ∧
      S ⊆ (A ×ˢ univ) ∪ (univ ×ˢ B) ∧ μ A+ν B ≤ v := by
  classical
  have hNe : Nonempty X ∧ Nonempty Y ∨ S=∅ := by
    cases Set.eq_empty_or_nonempty S with
    | inl h => exact Or.inr h
    | inr h => obtain ⟨z,_⟩ := h; exact Or.inl ⟨⟨z.1⟩,⟨z.2⟩⟩
  rcases hNe with ⟨⟨x₀⟩,⟨y₀⟩⟩|rfl
  · let a := μ univ+ν univ+1
    have a0 : a≠0 := by simp [a]
    have aT : a≠∞ := by simp [a,measure_ne_top]
    let μ' := paddedLaw x₀ μ a
    let ν' := paddedLaw y₀ ν a
    let _ : IsProbabilityMeasure μ' := paddedLaw_probability x₀ μ a0 aT (le_self_add.trans le_self_add)
    let _ : IsProbabilityMeasure ν' := paddedLaw_probability y₀ ν a0 aT (le_add_self.trans le_self_add)
    let i : X → X×Bool := oldSlot
    let j : Y → Y×Bool := oldSlot
    have mi : MeasurableEmbedding i := oldSlot_embedding
    have mj : MeasurableEmbedding j := oldSlot_embedding
    let R := Prod.map i j '' S
    have hR : AnalyticSet R := analytic_image_under_Borel_map hS (mi.prodMap mj).measurable
    have hv' : a⁻¹*v ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 a0) hv
    have upper' (q : Measure ((X×Bool)×(Y×Bool))) [IsFiniteMeasure q]
        (hx : q.fst ≤ μ') (hy : q.snd ≤ ν') (hq : ∀ᵐ z ∂q, z∈R) : q univ ≤ a⁻¹*v := by
      have rx : ∀ᵐ x ∂q.fst, x∈range i :=
        (ae_map_iff measurable_fst.aemeasurable mi.measurableSet_range).2
          (hq.mono (fun _ ⟨w,_,e⟩ => ⟨w.1,congrArg Prod.fst e⟩))
      have ry : ∀ᵐ y ∂q.snd, y∈range j :=
        (ae_map_iff measurable_snd.aemeasurable mj.measurableSet_range).2
          (hq.mono (fun _ ⟨w,_,e⟩ => ⟨w.2,congrArg Prod.snd e⟩))
      have qx : q.fst ≤ (a⁻¹ • μ).map i := by
        rw [← paddedLaw_on_range x₀ μ a,← Measure.restrict_eq_self_of_ae_mem rx]
        exact Measure.restrict_mono_measure hx _
      have qy : q.snd ≤ (a⁻¹ • ν).map j := by
        rw [← paddedLaw_on_range y₀ ν a,← Measure.restrict_eq_self_of_ae_mem ry]
        exact Measure.restrict_mono_measure hy _
      obtain ⟨K,mK,hKR,hqK⟩ := analytic_borel_carrier q hR (ae_iff.mp hq)
      have hqFull : q K=q univ := by rw [← Measure.restrict_apply_univ,Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hqK)]
      obtain ⟨Q,hf,hX,hY,hS,hMass⟩ :=
        physical_subplan_from_compact_image mi mj (a⁻¹ • μ) (a⁻¹ • ν) q qx qy S K mK hKR
      let _ := hf
      have hFin : IsFiniteMeasure (a • Q) := ⟨by
        rw [Measure.smul_apply]
        exact ENNReal.mul_lt_top aT.lt_top (measure_lt_top _ _)⟩
      have scaleX : (a • Q).fst ≤ μ := by
        change (a • Q).map Prod.fst ≤ _
        rw [Measure.map_smul _ measurable_fst.aemeasurable]
        calc
          _ ≤ a • (a⁻¹ • μ) := by
            intro A
            simp only [Measure.smul_apply,smul_eq_mul]
            exact mul_le_mul_of_nonneg_left (hX A) (show (0:ℝ≥0∞)≤a from bot_le)
          _ = _ := by rw [smul_smul,ENNReal.mul_inv_cancel a0 aT,one_smul]
      have scaleY : (a • Q).snd ≤ ν := by
        change (a • Q).map Prod.snd ≤ _
        rw [Measure.map_smul _ measurable_snd.aemeasurable]
        calc
          _ ≤ a • (a⁻¹ • ν) := by
            intro A
            simp only [Measure.smul_apply,smul_eq_mul]
            exact mul_le_mul_of_nonneg_left (hY A) (show (0:ℝ≥0∞)≤a from bot_le)
          _ = _ := by rw [smul_smul,ENNReal.mul_inv_cancel a0 aT,one_smul]
      have hFull := hUpper (a • Q) scaleX scaleY (Measure.ae_smul_measure hS a)
      rw [Measure.smul_apply,smul_eq_mul,hMass,hqFull] at hFull
      have hh := mul_le_mul_of_nonneg_left hFull (show 0≤a⁻¹ from bot_le)
      rwa [← mul_assoc,ENNReal.inv_mul_cancel a0 aT,one_mul] at hh
    obtain ⟨A,B,mA,mB,hCov,hCost⟩ := pointwise_strips_of_analytic_subplan_upper_bound μ' ν' R hR
      (a⁻¹*v) hv' upper'
    refine ⟨i ⁻¹' A,j ⁻¹' B,mi.measurable mA,mj.measurable mB,?_,?_⟩
    · intro z hz
      exact hCov (mem_image_of_mem _ hz)
    · have h := (add_le_add (paddedLaw_lower_on_image x₀ μ a A) (paddedLaw_lower_on_image y₀ ν a B)).trans hCost
      rw [← mul_add] at h
      have hh := mul_le_mul_of_nonneg_left h (show 0≤a from bot_le)
      rwa [← mul_assoc,ENNReal.mul_inv_cancel a0 aT,one_mul,← mul_assoc,
        ENNReal.mul_inv_cancel a0 aT,one_mul] at hh
  · exact ⟨∅,∅,MeasurableSet.empty,MeasurableSet.empty,empty_subset _,by simp⟩

#print axioms pointwise_finite_budget_strips



def StripCover {X Y : Type*} (S : Set (X×Y)) (p : Set X × Set Y) : Prop :=
  ∀ z∈S, z.1∈p.1 ∨ z.2∈p.2

def stripCost {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (p : Set X × Set Y) : ℝ≥0∞ :=
  μ p.1 + ν p.2

private def crossedJoin {X Y : Type*} (p q : Set X × Set Y) : Set X × Set Y :=
  (p.1∪q.1,p.2∩q.2)

private def crossedMeet {X Y : Type*} (p q : Set X × Set Y) : Set X × Set Y :=
  (p.1∩q.1,p.2∪q.2)

private theorem crossedJoin_covers {X Y : Type*} {S : Set (X×Y)} {p q : Set X×Set Y}
    (hP : StripCover S p) (hQ : StripCover S q) : StripCover S (crossedJoin p q) := by
  intro z hz
  rcases hP z hz with h|h
  · exact Or.inl (Or.inl h)
  rcases hQ z hz with h'|h'
  · exact Or.inl (Or.inr h')
  · exact Or.inr ⟨h,h'⟩

private theorem crossedMeet_covers {X Y : Type*} {S : Set (X×Y)} {p q : Set X×Set Y}
    (hP : StripCover S p) (hQ : StripCover S q) : StripCover S (crossedMeet p q) := by
  intro z hz
  rcases hP z hz with h|h
  · rcases hQ z hz with h'|h'
    · exact Or.inl ⟨h,h'⟩
    · exact Or.inr (Or.inr h')
  · exact Or.inr (Or.inl h)

private theorem crossed_cost_partition {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) {p q : Set X×Set Y}
    (mX : MeasurableSet q.1) (mY : MeasurableSet q.2) :
    stripCost μ ν (crossedJoin p q) + stripCost μ ν (crossedMeet p q) =
      stripCost μ ν p + stripCost μ ν q := by
  have hx := measure_union_add_inter (μ:=μ) p.1 mX
  have hy := measure_union_add_inter (μ:=ν) p.2 mY
  dsimp [stripCost,crossedJoin,crossedMeet]
  calc
    _ = (μ (p.1∪q.1)+μ (p.1∩q.1)) + (ν (p.2∪q.2)+ν (p.2∩q.2)) := by ac_rfl
    _ = _ := by rw [hx,hy]; ac_rfl

private def backJoin {X Y : Type*} (p : ℕ → Set X×Set Y) (n : ℕ) : ℕ → Set X×Set Y
  | 0 => p n
  | k+1 => crossedJoin (p n) (backJoin p (n+1) k)

private theorem backJoin_mono_fst {X Y : Type*} (p : ℕ → Set X×Set Y) (n : ℕ) :
    Monotone (fun k => (backJoin p n k).1) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing n with
  | zero => exact subset_union_left
  | succ k ih => exact union_subset_union Subset.rfl (ih (n+1))

private theorem backJoin_anti_snd {X Y : Type*} (p : ℕ → Set X×Set Y) (n : ℕ) :
    Antitone (fun k => (backJoin p n k).2) := by
  apply antitone_nat_of_succ_le
  intro k
  induction k generalizing n with
  | zero => exact inter_subset_left
  | succ k ih => exact inter_subset_inter Subset.rfl (ih (n+1))

/-- The exact increasing-family crossed-cut argument for an arbitrary
sigma-finite right budget and a finite left budget. No regularity of
the underlying spaces beyond the finite-pricing input enters here. -/
theorem one_sided_sigma_cut_from_finite_prices {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y)
    [SigmaFinite ν] (S : Set (X×Y)) (v : ℝ≥0∞) (hv : v≠∞)
    (p : ℕ → Set X×Set Y) (u : ℕ→ℝ≥0∞)
    (mp : ∀ n, MeasurableSet (p n).1 ∧ MeasurableSet (p n).2)
    (hCov : ∀ n, StripCover (S ∩ (univ ×ˢ spanningSets ν n)) (p n))
    (hNear : ∀ n, stripCost μ (ν.restrict (spanningSets ν n)) (p n) ≤ u n)
    (hUp : ∀ n,u n≤v)
    (hLow : ∀ n q, MeasurableSet q.1 → MeasurableSet q.2 →
      StripCover (S ∩ (univ ×ˢ spanningSets ν n)) q →
      u n ≤ stripCost μ (ν.restrict (spanningSets ν n)) q) :
    ∃ A : Set X, ∃ B : Set Y, MeasurableSet A ∧ MeasurableSet B ∧
      S ⊆ (A ×ˢ univ) ∪ (univ ×ˢ B) ∧ μ A+ν B ≤ v := by
  let J := backJoin p
  let νn (n : ℕ) := ν.restrict (spanningSets ν n)
  let D (n : ℕ) := S ∩ (univ ×ˢ spanningSets ν n)
  have hMono : Monotone D := fun _ _ h => inter_subset_inter Subset.rfl (prod_mono Subset.rfl (monotone_spanningSets ν h))
  have hMν : Monotone νn := fun _ _ h => Measure.restrict_mono (monotone_spanningSets ν h) le_rfl
  have mJ (n k : ℕ) : MeasurableSet (J n k).1 ∧ MeasurableSet (J n k).2 := by
    induction k generalizing n with
    | zero => exact mp n
    | succ k ih => exact ⟨(mp n).1.union (ih (n+1)).1,(mp n).2.inter (ih (n+1)).2⟩
  have hJ (n k : ℕ) : StripCover (D n) (J n k) := by
    induction k generalizing n with
    | zero => exact hCov n
    | succ k ih => exact crossedJoin_covers (hCov n) (fun z hz => ih (n+1) z (hMono (Nat.le_succ n) hz))
  have hBound (n k : ℕ) : stripCost μ (νn n) (J n k) ≤ v := by
    induction k generalizing n with
    | zero => exact (hNear n).trans (hUp n)
    | succ k ih =>
      let R := J (n+1) k
      let M := crossedMeet (p n) R
      have mh : StripCover (D n) M :=
        crossedMeet_covers (hCov n) (fun z hz => hJ (n+1) k z (hMono (Nat.le_succ n) hz))
      have hl := hLow n M ((mp n).1.inter (mJ (n+1) k).1) ((mp n).2.union (mJ (n+1) k).2) mh
      have hc := crossed_cost_partition μ (νn n) (mJ (n+1) k).1 (mJ (n+1) k).2
        (p:=p n)
      have hn : u n ≠ ∞ := ne_top_of_le_ne_top hv (hUp n)
      apply ENNReal.le_of_add_le_add_right hn
      calc
        _ ≤ stripCost μ (νn n) (J n (k+1)) + stripCost μ (νn n) M := add_le_add le_rfl hl
        _ = stripCost μ (νn n) (p n) + stripCost μ (νn n) R := hc
        _ ≤ u n + v := add_le_add (hNear n) (by
          exact (add_le_add le_rfl (hMν (Nat.le_succ n) R.2)).trans (ih (n+1)))
        _ = _ := add_comm _ _
  let A₀ (n : ℕ) := ⋃ k, (J n k).1
  let B₀ (n : ℕ) := ⋂ k, (J n k).2
  have mA₀ (n : ℕ) : MeasurableSet (A₀ n) := MeasurableSet.iUnion fun k => (mJ n k).1
  have mB₀ (n : ℕ) : MeasurableSet (B₀ n) := MeasurableSet.iInter fun k => (mJ n k).2
  have hC (n : ℕ) : StripCover (D n) (A₀ n,B₀ n) := by
    intro z hz
    by_cases hx : z.1∈A₀ n
    · exact Or.inl hx
    · exact Or.inr (mem_iInter.2 fun k => (hJ n k z hz).resolve_left (fun h => hx (mem_iUnion.2 ⟨k,h⟩)))
  have hB (n : ℕ) : stripCost μ (νn n) (A₀ n,B₀ n) ≤ v := by
    change μ (⋃ k, (J n k).1)+(νn n) (B₀ n) ≤ _
    rw [(backJoin_mono_fst p n).measure_iUnion,ENNReal.iSup_add]
    exact iSup_le fun k => (add_le_add le_rfl (measure_mono (iInter_subset _ k))).trans (hBound n k)
  have ha : Antitone A₀ := by
    apply antitone_nat_of_succ_le
    intro n x hx
    obtain ⟨k,hk⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨k+1,Or.inr hk⟩
  have hb : Monotone B₀ := by
    apply monotone_nat_of_le_succ
    intro n y hy
    exact mem_iInter.2 (fun k => (mem_iInter.1 hy (k+1)).2)
  let A := ⋂ n, A₀ n
  let B := ⋃ n, B₀ n
  have mA : MeasurableSet A := MeasurableSet.iInter mA₀
  have mB : MeasurableSet B := MeasurableSet.iUnion mB₀
  refine ⟨A,B,mA,mB,?_,?_⟩
  · intro z hz
    have hy : z.2∈⋃ n, spanningSets ν n := by rw [iUnion_spanningSets]; exact mem_univ _
    obtain ⟨N,hN⟩ := mem_iUnion.1 hy
    by_cases zA : z.1∈A
    · exact Or.inl ⟨zA,mem_univ _⟩
    · have hn : ∃ n, z.1∉A₀ n := by simpa only [A,mem_iInter,not_forall] using zA
      obtain ⟨n,hn⟩ := hn
      let k := max N n
      have hkX : z.1∉A₀ k := fun h => hn (ha (le_max_right _ _) h)
      have hYZ := (hC k z ⟨hz,mem_univ _,monotone_spanningSets ν (le_max_left _ _) hN⟩).resolve_left hkX
      exact Or.inr ⟨mem_univ _,mem_iUnion.2 ⟨k,hYZ⟩⟩
  · have hFixed (n : ℕ) : μ A+νn n B ≤ v := by
      rw [show B=⋃ k, B₀ k from rfl,hb.measure_iUnion,ENNReal.add_iSup]
      refine iSup_le fun k => ?_
      let l := max n k
      have hleX : μ A ≤ μ (A₀ l) := measure_mono (iInter_subset _ _)
      have hleY : νn n (B₀ k) ≤ νn l (B₀ l) :=
        (hMν (le_max_left _ _) _).trans (measure_mono (hb (le_max_right _ _)))
      exact (add_le_add hleX hleY).trans (hB l)
    rw [← Measure.iSup_restrict_spanningSets (μ:=ν) B,ENNReal.add_iSup]
    exact iSup_le hFixed

#print axioms one_sided_sigma_cut_from_finite_prices



private noncomputable def truncatedMassCap {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) (S : Set (X×Y)) :
    ℝ≥0∞ := ⨆ T : PhysicalFeasiblePlan μ ν S, T.law univ

private theorem subplan_finite_of_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] {ν : Measure Y} {S : Set (X×Y)}
    (P : PhysicalFeasiblePlan μ ν S) : IsFiniteMeasure P.law := by
  have H := P.first univ
  rw [Measure.fst_univ] at H
  exact ⟨H.trans_lt (measure_lt_top μ _)⟩

/-- Pointwise analytic cut theorem with one finite and one
sigma-finite marginal, in the actual original Borel spaces. -/
theorem pointwise_sigma_right_strips {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [SigmaFinite ν]
    (S : Set (X×Y)) (hS : AnalyticSet S) (v : ℝ≥0∞) (hv : v ≠ ∞)
    (hUpper : ∀ (p : Measure (X×Y)) [IsFiniteMeasure p],
      p.fst ≤ μ → p.snd ≤ ν → (∀ᵐ z ∂p, z∈S) → p univ ≤ v) :
    ∃ A : Set X, ∃ B : Set Y, MeasurableSet A ∧ MeasurableSet B ∧
      S ⊆ (A ×ˢ univ) ∪ (univ ×ˢ B) ∧ μ A+ν B ≤ v := by
  let R (n : ℕ) := S ∩ (univ ×ˢ spanningSets ν n)
  let νn (n : ℕ) := ν.restrict (spanningSets ν n)
  let c (n : ℕ) := truncatedMassCap μ (νn n) (R n)
  have mR (n : ℕ) : AnalyticSet (R n) :=
    analytic_inter hS (MeasurableSet.univ.prod (measurableSet_spanningSets ν n)).analyticSet
  have hcUp (n : ℕ) : c n≤v := by
    refine iSup_le fun P => ?_
    let _ := subplan_finite_of_left μ P
    exact hUpper P.law P.first (P.second.trans Measure.restrict_le_self) (P.carried.mono fun _ h => h.1)
  have hExact (n : ℕ) :
      ∃ p : Set X×Set Y, MeasurableSet p.1 ∧ MeasurableSet p.2 ∧ StripCover (R n) p ∧
        stripCost μ (νn n) p ≤ c n := by
    let _ : IsFiniteMeasure (νn n) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_spanningSets_lt_top ν n⟩
    obtain ⟨A,B,mA,mB,hCov,hc⟩ := pointwise_finite_budget_strips μ (νn n) (R n) (mR n)
      (c n) (ne_top_of_le_ne_top hv (hcUp n)) (fun t _ hx hy he =>
        le_iSup (fun P : PhysicalFeasiblePlan μ (νn n) (R n) => P.law univ) ⟨t,hx,hy,he⟩)
    refine ⟨(A,B),mA,mB,?_,hc⟩
    intro z hz
    rcases hCov hz with h|h
    · exact Or.inl h.1
    · exact Or.inr h.2
  choose p hp using hExact
  refine one_sided_sigma_cut_from_finite_prices μ ν S v hv p c
    (fun n => ⟨(hp n).1,(hp n).2.1⟩) (fun n => (hp n).2.2.1) (fun n => (hp n).2.2.2) hcUp ?_
  intro n q mA mB hq
  refine iSup_le fun P => ?_
  exact strip_cover_bounds_plan P.law μ (νn n) q.1 q.2 mA mB P.first P.second (P.carried.mono hq)

#print axioms pointwise_sigma_right_strips

end InvariantsUniversality.Transport.SigmaCuts

namespace InvariantsUniversality.Transport.LocalCrossing

def expansion {G X : Type*} [SMul G X] (U : Set G) (B : Set X) : Set X :=
  {y | ∃ g ∈ U, ∃ x ∈ B, g • x = y}

def crossingRelation {G X : Type*} [SMul G X] (U : Set G) (A : Set X) : Set (X×X) :=
  {z | z.1∈A ∧ z.2∉A ∧ ∃ g∈U, g • z.1=z.2}

noncomputable def crossingMass {G X : Type*} [SMul G X] [MeasurableSpace X]
    (μ : Measure X) (U : Set G) (A : Set X) : ℝ≥0∞ :=
  ⨆ T : PhysicalFeasiblePlan μ μ (crossingRelation U A), T.law univ

theorem expansion_mono {G X : Type*} [SMul G X] {U V : Set G} {A B : Set X}
    (hU : U⊆V) (hA : A⊆B) : expansion U A ⊆ expansion V B := by
  rintro y ⟨g,hg,x,hx,rfl⟩
  exact ⟨g,hU hg,x,hA hx,rfl⟩

theorem crossing_strip_upper {G X : Type*} [SMul G X] [MeasurableSpace X]
    (μ : Measure X) (U : Set G) (A : Set X) (L R : Set X) (mL : MeasurableSet L) (mR : MeasurableSet R)
    (hCov : ∀ z ∈ crossingRelation U A, z.1 ∈ L ∨ z.2 ∈ R) :
    crossingMass μ U A ≤ μ L + μ R := by
  refine iSup_le fun T => ?_
  exact strip_cover_bounds_plan T.law μ μ L R mL mR T.first T.second (T.carried.mono hCov)

theorem crossing_strip_from_compact_inner {G X : Type*} [SMul G X] [MeasurableSpace X]
    (μ : Measure X) (U : Set G) {A K : Set X} (mA : MeasurableSet A) (mK : MeasurableSet K) :
    crossingMass μ U A ≤ μ (A\K) + μ (expansion U K \ A) := by
  rw [← measure_toMeasurable (μ:=μ) (expansion U K \ A)]
  refine crossing_strip_upper μ U A (A\K) _ (mA.diff mK) (measurableSet_toMeasurable _ _) ?_
  rintro z ⟨hx,hy,g,hg,he⟩
  by_cases h : z.1∈K
  · exact Or.inr (subset_toMeasurable _ _ ⟨⟨g,hg,z.1,h,he⟩,hy⟩)
  · exact Or.inl ⟨hx,h⟩

private theorem analytic_nullMeasurableSet_sigmaFinite {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [SigmaFinite μ] {A : Set X}
    (hA : AnalyticSet A) : NullMeasurableSet A μ := by
  obtain ⟨q,hq,hμ,hqμ⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  let _ := hq
  exact (analytic_nullMeasurableSet q hA).mono_ac hμ

private theorem expansion_analytic {G X : Type*} [TopologicalSpace G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [SMul G X] [ContinuousSMul G X]
    {U : Set G} {K : Set X} (mU : MeasurableSet U) (mK : MeasurableSet K) :
    AnalyticSet (expansion U K) := by
  have e : expansion U K = (fun xy : G×X => xy.1 • xy.2) '' (U ×ˢ K) := by
    ext y
    constructor
    · rintro ⟨g,hg,x,hx,rfl⟩
      exact ⟨(g,x),⟨hg,hx⟩,rfl⟩
    · rintro ⟨⟨g,x⟩,⟨hg,hx⟩,rfl⟩
      exact ⟨g,hg,x,hx,rfl⟩
  rw [e]
  exact (mU.prod mK).analyticSet_image continuous_smul.measurable

theorem localized_crossing_vanishes_from_finite_expansion {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
    (μ : Measure X) [SigmaFinite μ] {A K : Set X} (mA : MeasurableSet A)
    (Kc : IsClosed K) (hK : K⊆A) {V : Set G} (oV : IsOpen V) (eV : (1:G)∈V)
    (finiteV : μ (expansion V K) ≠ ∞) (ε : ℝ≥0∞) (εp : 0<ε) :
    ∃ U : Set G, IsOpen U ∧ (1:G)∈U ∧ (∀ g∈U,g⁻¹∈U) ∧ U⊆V ∧
      crossingMass μ U A ≤ μ (A\K) + ε := by
  classical
  let _ := TopologicalSpace.metrizableSpaceMetric G
  let B (n : ℕ) : Set G := Metric.ball (1:G) (1/(n+1:ℝ))
  let W (n : ℕ) := V ∩ B n
  let U (n : ℕ) := W n ∩ (fun g : G => g⁻¹) ⁻¹' W n
  have oW (n) : IsOpen (W n) := oV.inter Metric.isOpen_ball
  have oU (n) : IsOpen (U n) := (oW n).inter ((oW n).preimage continuous_inv)
  have eU (n) : (1:G)∈U n := by
    simp only [U,W,B,mem_inter_iff,mem_preimage,inv_one,Metric.mem_ball,dist_self,eV,true_and,and_self]
    positivity
  have hW : Antitone W := by
    intro n m h x hx
    refine ⟨hx.1,?_⟩
    exact Metric.ball_subset_ball (by
      have hnm : (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast h
      exact one_div_le_one_div_of_le (by positivity) (by linarith)) hx.2
  have hU : Antitone U := fun n m h x hx => ⟨hW h hx.1,hW h hx.2⟩
  let Q (n : ℕ) := expansion (U n) K \ A
  have mQ (n) : NullMeasurableSet (Q n) μ :=
    (analytic_nullMeasurableSet_sigmaFinite μ (expansion_analytic (oU n).measurableSet Kc.measurableSet)).diff
      mA.nullMeasurableSet
  have hQ : Antitone Q := fun i j h => sdiff_subset_sdiff_left (expansion_mono (hU h) Subset.rfl)
  have finQ : μ (Q 0) ≠ ∞ :=
    ne_top_of_le_ne_top finiteV (measure_mono (sdiff_subset.trans (expansion_mono (fun _ h => h.1.1) Subset.rfl)))
  have iQ : (⋂ n, Q n)=∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro x hx
    have hp (n) : x∈Q n := mem_iInter.1 hx n
    choose g hg y hy he using fun n => (hp n).1
    have g_lim : Tendsto g atTop (𝓝 1) := by
      apply Metric.tendsto_atTop.2
      intro δ hδ
      have hm (n : ℕ) : dist (g n) 1 < 1/(n+1:ℝ) := (hg n).1.2
      obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
      refine ⟨N,fun n hn => (hm n).trans_le ?_⟩
      have hpos : (0:ℝ) < n+1 := by positivity
      have h' : 1/δ ≤ (n+1:ℝ) := by
        have h'' : (N:ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact (div_le_iff₀ hpos).2 (by
        have h'' := (div_le_iff₀ hδ).mp h'
        linarith)
    have y_lim : Tendsto y atTop (𝓝 x) := by
      have ge : y = fun n => (g n)⁻¹ • x := by
        funext n
        rw [← he n, inv_smul_smul]
      rw [ge]
      simpa only [inv_one,one_smul] using g_lim.inv.smul (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
    have h_mem_K : x∈K := Kc.mem_of_tendsto y_lim (Eventually.of_forall hy)
    exact (hp 0).2 (hK h_mem_K)
  have hi : (⨅ n, μ (Q n)) = 0 := by
    rw [← hQ.measure_iInter mQ ⟨0,finQ⟩,iQ,measure_empty]
  obtain ⟨n,hn⟩ := iInf_lt_iff.1 (hi.symm ▸ εp)
  refine ⟨U n,oU n,eU n,fun g hg => ?_,fun g hg => hg.1.1,?_⟩
  · exact ⟨hg.2,show g⁻¹⁻¹∈W n from by rw [inv_inv]; exact hg.1⟩
  · exact (crossing_strip_from_compact_inner μ (U n) mA Kc.measurableSet).trans (add_le_add_right hn.le _)

#print axioms localized_crossing_vanishes_from_finite_expansion



/-- The countable cover in literal clause (3), with no local finiteness
of the original topology assumed. -/
def HasFiniteExpansionPatches {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
    [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∃ B : ℕ → Set X, ∃ V : ℕ → Set G,
    (∀ n, MeasurableSet (B n) ∧ IsOpen (V n) ∧ (1:G)∈V n ∧ μ (expansion (V n) (B n)) ≠ ∞) ∧
    μ ((⋃ n, B n)ᶜ)=0

/-- Printed (3) -> (2) in any compatible continuous realization.
Only inner regularity on finite-measure events and finite patch
expansions enter; the estimate is for the original physical subplans. -/
theorem localized_crossing_vanishes_of_patches_continuous {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
    (μ : Measure X) [SigmaFinite μ] (hPatch : HasFiniteExpansionPatches (G:=G) μ)
    {A : Set X} (mA : MeasurableSet A) (fA : μ A ≠ ∞)
    (ε : ℝ) (εp : 0<ε) :
    ∃ U : Set G, IsOpen U ∧ (1:G)∈U ∧ (∀ g∈U,g⁻¹∈U) ∧ crossingMass μ U A ≤ ENNReal.ofReal ε := by
  obtain ⟨B,V,hB,hCover⟩ := hPatch
  let C (N : ℕ) := ⋃ j : Fin (N+1), B j.val
  have mC (N : ℕ) : MeasurableSet (C N) := MeasurableSet.iUnion fun j => (hB j.val).1
  have hC : Monotone C := by
    intro N M h x hx
    obtain ⟨i,hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨⟨i.val, i.isLt.trans_le (Nat.succ_le_succ h)⟩,hi⟩
  have iC : (⋃ N, C N) = ⋃ n, B n := by
    ext x
    constructor
    · intro hx
      obtain ⟨N,hx⟩ := mem_iUnion.1 hx
      obtain ⟨i,hi⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i.val,hi⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨⟨i,Nat.lt_succ_self i⟩,hi⟩⟩
  let δ := ENNReal.ofReal (ε/4)
  have dp : 0<δ := ENNReal.ofReal_pos.mpr (by positivity)
  have hD : Antitone fun N => A \ C N := fun n m h => sdiff_subset_sdiff_right (hC h)
  have hNull : μ (⋂ N, A \ C N) = 0 := by
    have eq : (⋂ N,(C N)ᶜ) = (⋃ N, C N)ᶜ := (compl_iUnion _).symm
    simp_rw [sdiff_eq,← inter_iInter,eq,iC]
    exact measure_mono_null inter_subset_right hCover
  rw [hD.measure_iInter (fun N => (mA.diff (mC N)).nullMeasurableSet)
    ⟨0,ne_top_of_le_ne_top fA (measure_mono sdiff_subset)⟩] at hNull
  obtain ⟨N,hN⟩ := iInf_lt_iff.1 (hNull.symm ▸ dp)
  have mP : MeasurableSet (A∩C N) := mA.inter (mC N)
  have fP : μ (A∩C N) ≠ ∞ := ne_top_of_le_ne_top fA (measure_mono inter_subset_left)
  obtain ⟨K,hK,hKc,hLoss⟩ := mP.exists_isCompact_sdiff_lt fP dp.ne'
  let W := ⋂ i : Fin (N+1), V i.val
  have oW : IsOpen W := isOpen_iInter_of_finite (fun i => (hB i.val).2.1)
  have eW : (1:G)∈W := mem_iInter.2 fun i => (hB i.val).2.2.1
  have hFiniteW : μ (expansion W K) ≠ ∞ := by
    have hCoverK : expansion W K ⊆ ⋃ j : Fin (N+1), expansion (V j.val) (B j.val) := by
      rintro y ⟨g,hg,x,hx,rfl⟩
      obtain ⟨j,hj⟩ := mem_iUnion.1 (hK hx).2
      exact mem_iUnion.2 ⟨j,⟨g,mem_iInter.1 hg j,x,hj,rfl⟩⟩
    refine ne_top_of_le_ne_top ?_ ((measure_mono hCoverK).trans (measure_iUnion_le _))
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr (fun j _ => (hB j.val).2.2.2)
  obtain ⟨U,oU,eU,sU,_,hU⟩ := localized_crossing_vanishes_from_finite_expansion μ mA hKc.isClosed
    (hK.trans inter_subset_left) oW eW hFiniteW δ dp
  refine ⟨U,oU,eU,sU,hU.trans ?_⟩
  have hDiff : A\K ⊆ (A\C N) ∪ ((A∩C N)\K) := by
    intro x hx
    by_cases h : x∈C N
    · exact Or.inr ⟨⟨hx.1,h⟩,hx.2⟩
    · exact Or.inl ⟨hx.1,h⟩
  calc
    μ (A\K)+δ ≤ μ (A\C N)+μ ((A∩C N)\K)+δ :=
      add_le_add ((measure_mono hDiff).trans (measure_union_le _ _)) le_rfl
    _ ≤ δ+δ+δ := add_le_add (add_le_add hN.le hLoss.le) le_rfl
    _ ≤ ENNReal.ofReal ε := by
      dsimp [δ]
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ ε/4) (by positivity : 0 ≤ ε/4),
        ← ENNReal.ofReal_add (by positivity : 0 ≤ ε/4+ε/4) (by positivity : 0 ≤ ε/4)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

#print axioms localized_crossing_vanishes_of_patches_continuous



theorem expansion_image_eq {G X Y : Type*} [SMul G X] [SMul G Y] (e : X → Y)
    (he : ∀ (g : G) (x : X), e (g • x)=g • e x) (U : Set G) (B : Set X) :
    expansion U (e '' B) = e '' expansion U B := by
  ext y
  constructor
  · rintro ⟨g,hg,_,⟨x,hx,rfl⟩,hu⟩
    exact ⟨g • x,⟨g,hg,x,hx,rfl⟩,(he g x).trans hu⟩
  · rintro ⟨_,⟨g,hg,x,hx,rfl⟩,rfl⟩
    exact ⟨g,hg,e x,⟨x,hx,rfl⟩,(he g x).symm⟩

theorem crossingMass_mono_equivariant_model {G X Y : Type*}
    [SMul G X] [SMul G Y] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {e : X → Y} (me : MeasurableEmbedding e)
    (he : ∀ (g : G) (x : X), e (g • x)=g • e x) (U : Set G) (A : Set X) :
    crossingMass μ U A ≤ crossingMass (μ.map e) U (e '' A) := by
  refine iSup_le fun P => ?_
  let q := P.law.map (Prod.map e e)
  have hp : (Prod.map e e : X×X→Y×Y) ⁻¹' (crossingRelation U (e '' A)) =
      crossingRelation U A := by
    ext z
    constructor
    · rintro ⟨hx,hy,g,hg,hz⟩
      exact ⟨me.injective.mem_set_image.mp hx,fun h => hy ⟨_,h,rfl⟩,g,hg,
        me.injective ((he g z.1).trans hz)⟩
    · rintro ⟨hx,hy,g,hg,hz⟩
      exact ⟨⟨_,hx,rfl⟩,fun h => hy (me.injective.mem_set_image.mp h),g,hg,
        (he g z.1).symm.trans (congrArg e hz)⟩
  have fq : q.fst ≤ μ.map e := by
    change (P.law.map (Prod.map e e)).map Prod.fst ≤ μ.map e
    rw [Measure.map_map measurable_fst (me.measurable.prodMap me.measurable),
      ← show (P.law.map Prod.fst).map e=P.law.map (Prod.fst ∘ Prod.map e e) from
        Measure.map_map me.measurable measurable_fst]
    exact Measure.map_mono P.first me.measurable
  have sq : q.snd ≤ μ.map e := by
    change (P.law.map (Prod.map e e)).map Prod.snd ≤ μ.map e
    rw [Measure.map_map measurable_snd (me.measurable.prodMap me.measurable),
      ← show (P.law.map Prod.snd).map e=P.law.map (Prod.snd ∘ Prod.map e e) from
        Measure.map_map me.measurable measurable_snd]
    exact Measure.map_mono P.second me.measurable
  have hAE : ∀ᵐ z ∂q, z∈crossingRelation U (e '' A) := by
    apply (me.prodMap me).ae_map_iff.mpr
    change ∀ᵐ z ∂P.law, z∈(Prod.map e e : X×X→Y×Y) ⁻¹' (crossingRelation U (e '' A))
    rw [hp]
    exact P.carried
  have hr : q univ = P.law univ := by
    rw [show q = P.law.map (Prod.map e e) from rfl,
      Measure.map_apply (me.measurable.prodMap me.measurable) MeasurableSet.univ,preimage_univ]
  rw [← hr]
  exact le_iSup (fun T : PhysicalFeasiblePlan (μ.map e) (μ.map e) (crossingRelation U (e '' A)) =>
    T.law univ) ⟨q,fq,sq,hAE⟩

theorem finiteExpansionPatches_image {G X Y : Type*}
    [Group G] [TopologicalSpace G] [MulAction G X] [MulAction G Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} (hP : HasFiniteExpansionPatches (G:=G) μ)
    {e : X → Y} (me : MeasurableEmbedding e)
    (he : ∀ (g : G) (x : X), e (g • x)=g • e x) :
    HasFiniteExpansionPatches (G:=G) (μ.map e) := by
  obtain ⟨B,V,hB,hCov⟩ := hP
  refine ⟨fun n => e '' B n,V,fun n => ?_,?_⟩
  · refine ⟨me.measurableSet_image' (hB n).1,(hB n).2.1,(hB n).2.2.1,?_⟩
    rw [expansion_image_eq e he,me.map_apply,preimage_image_eq _ me.injective]
    exact (hB n).2.2.2
  · rw [← image_iUnion,me.map_apply,preimage_compl,preimage_image_eq _ me.injective]
    exact hCov

/-- The patch-to-crossing implication on the original merely Borel
spatial action, via the verified actual equivariant compact model. -/
theorem localized_crossing_vanishes_of_patches {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] (mAct : Measurable (fun w : G × X => w.1 • w.2))
    (μ : Measure X) [SigmaFinite μ] (hPatch : HasFiniteExpansionPatches (G:=G) μ)
    {A : Set X} (mA : MeasurableSet A) (fA : μ A ≠ ∞)
    (ε : ℝ) (εp : 0<ε) :
    ∃ U : Set G, IsOpen U ∧ (1:G)∈U ∧ (∀ g∈U,g⁻¹∈U) ∧ crossingMass μ U A ≤ ENNReal.ofReal ε := by
  obtain ⟨M⟩ := borel_action_compact_continuous_realization mAct
  let _top := M.topology
  let _meas := @borel M.Space M.topology
  let _borel : BorelSpace M.Space := ⟨rfl⟩
  let _act := M.action
  let _polish := M.polish
  let _cont := M.continuousAction
  let Λ := μ.map M.embed
  let _ : SigmaFinite Λ := M.embedding.sigmaFinite_map
  have hΛ := finiteExpansionPatches_image hPatch M.embedding M.equivariant
  have A' : Λ (M.embed '' A) ≠ ∞ := by
    change (μ.map M.embed) (M.embed '' A) ≠ ∞
    rw [M.embedding.map_apply,preimage_image_eq _ M.embedding.injective]
    exact fA
  obtain ⟨U,oU,eU,sU,hU⟩ := localized_crossing_vanishes_of_patches_continuous Λ hΛ
    (M.embedding.measurableSet_image' mA) A' ε εp
  exact ⟨U,oU,eU,sU,(crossingMass_mono_equivariant_model μ M.embedding M.equivariant U A).trans hU⟩

#print axioms localized_crossing_vanishes_of_patches



open InvariantsUniversality.Transport.SigmaCuts

theorem crossing_analytic_of_borel_action {G X : Type*}
    [TopologicalSpace G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [SMul G X] (mAct : Measurable (fun w : G×X => w.1 • w.2))
    {U : Set G} (mU : MeasurableSet U) {A : Set X} (mA : MeasurableSet A) :
    AnalyticSet (crossingRelation U A) := by
  let E : Set ((X×X)×G) := {w | w.1.1∈A ∧ w.1.2∉A ∧ w.2∈U ∧ w.2 • w.1.1=w.1.2}
  have mE : MeasurableSet E :=
    (mA.preimage (measurable_fst.comp measurable_fst)).inter
      ((mA.compl.preimage (measurable_snd.comp measurable_fst)).inter
      ((mU.preimage measurable_snd).inter
        (measurableSet_eq_fun
          (mAct.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
          (measurable_snd.comp measurable_fst))))
  have eq : crossingRelation U A = Prod.fst '' E := by
    ext z
    constructor
    · rintro ⟨hx,hy,g,hg,he⟩
      exact ⟨(z,g),⟨hx,hy,hg,he⟩,rfl⟩
    · rintro ⟨⟨p,g⟩,⟨hx,hy,hg,he⟩,rfl⟩
      exact ⟨hx,hy,g,hg,he⟩
  rw [eq]
  exact mE.analyticSet_image measurable_fst

/-- Literal cost-minimizing Borel pointwise strips at each fixed
neighborhood, even though the other side of the budget is infinite. -/
theorem local_crossing_minimum_strips {G X : Type*}
    [TopologicalSpace G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [SMul G X] (mAct : Measurable (fun w : G×X => w.1 • w.2))
    (μ : Measure X) [SigmaFinite μ] {U : Set G} (mU : MeasurableSet U)
    {A : Set X} (mA : MeasurableSet A) (hAf : μ A≠∞) :
    ∃ L R : Set X, MeasurableSet L ∧ MeasurableSet R ∧ L⊆A ∧
      (∀ z ∈ crossingRelation U A, z.1 ∈ L ∨ z.2 ∈ R) ∧
        μ L+μ R = crossingMass μ U A := by
  have bU : crossingMass μ U A ≤ μ A := by
    simpa only [measure_empty,add_zero] using
      crossing_strip_upper μ U A A ∅ mA MeasurableSet.empty (fun _ h => Or.inl h.1)
  let _ : IsFiniteMeasure (μ.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hAf.lt_top⟩
  obtain ⟨L,R,mL,mR,hCov,hCost⟩ :=
    pointwise_sigma_right_strips (μ.restrict A) μ (crossingRelation U A)
      (crossing_analytic_of_borel_action mAct mU mA) (crossingMass μ U A)
      (ne_top_of_le_ne_top hAf bU)
      (fun p _ hx hy hS => le_iSup (fun T : PhysicalFeasiblePlan μ μ (crossingRelation U A) =>
        T.law univ) ⟨p,hx.trans Measure.restrict_le_self,hy,hS⟩)
  have hC : ∀ z∈crossingRelation U A, z.1∈L∩A ∨ z.2∈R := by
    intro z hz
    rcases hCov hz with h|h
    · exact Or.inl ⟨h.1,hz.1⟩
    · exact Or.inr h.2
  refine ⟨L∩A,R,mL.inter mA,mR,inter_subset_right,hC,le_antisymm ?_ ?_⟩
  · rw [← Measure.restrict_apply mL]
    exact hCost
  · exact crossing_strip_upper μ U A _ _ (mL.inter mA) mR hC

def HasVanishingLocalCrossing {G X : Type*}
    [Group G] [TopologicalSpace G] [MulAction G X] [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ A : Set X, MeasurableSet A → μ A≠∞ → ∀ ε : ℝ, 0<ε →
    ∃ U : Set G, IsOpen U ∧ (1:G)∈U ∧ (∀ g∈U,g⁻¹∈U) ∧ crossingMass μ U A ≤ ENNReal.ofReal ε

/-- Printed (2) -> (3) on the original Borel space: retain the entire
true enlargement of each kept piece, rather than merely an a.e.
conditional enlargement. -/
theorem finite_patches_of_localized_crossing_vanishes {G X : Type*}
    [Group G] [TopologicalSpace G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    (μ : Measure X) [SigmaFinite μ] (hp : HasVanishingLocalCrossing (G:=G) μ) :
    HasFiniteExpansionPatches (G:=G) μ := by
  let _ := upgradeStandardBorel X
  have hAux (n k : ℕ) :
      ∃ B : Set X, ∃ U : Set G,
        MeasurableSet B ∧ IsOpen U ∧ (1:G)∈U ∧ μ (expansion U B) ≠ ∞ ∧
        B⊆spanningSets μ n ∧ μ (spanningSets μ n \ B) ≤ ENNReal.ofReal (1/(k+1:ℝ)) := by
    let A := spanningSets μ n
    have mA : MeasurableSet A := measurableSet_spanningSets μ n
    have hAf : μ A ≠ ∞ := (measure_spanningSets_lt_top μ n).ne
    let ε := 1/(k+1:ℝ)
    obtain ⟨U,oU,eU,_,hU⟩ := hp A mA hAf ε (by dsimp [ε]; positivity)
    obtain ⟨L,R,mL,_,hLA,hCov,hCost⟩ := local_crossing_minimum_strips mAct μ oU.measurableSet mA hAf
    let B := A\L
    have hB : expansion U B ⊆ A∪R := by
      rintro y ⟨g,hg,x,hx,rfl⟩
      by_cases hy : g • x∈A
      · exact Or.inl hy
      · exact Or.inr ((hCov (x,g • x) ⟨hx.1,hy,g,hg,rfl⟩).resolve_left hx.2)
    have hRf : μ R ≠ ∞ := ne_top_of_le_ne_top (ENNReal.ofReal_ne_top)
      (le_add_self.trans (hCost.le.trans hU))
    have hBF : μ (expansion U B) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hAf,hRf⟩) ((measure_mono hB).trans (measure_union_le _ _))
    refine ⟨B,U,mA.diff mL,oU,eU,hBF,sdiff_subset,?_⟩
    have hL : A\B=L := by
      change A\(A\L)=L
      rw [sdiff_sdiff_right_self,inter_eq_right.mpr hLA]
    rw [hL]
    exact le_self_add.trans (hCost.le.trans hU)
  choose C U h using hAux
  let B (i : ℕ) := C (Nat.unpair i).1 (Nat.unpair i).2
  let V (i : ℕ) := U (Nat.unpair i).1 (Nat.unpair i).2
  refine ⟨B,V,fun i => ⟨(h _ _).1,(h _ _).2.1,(h _ _).2.2.1,(h _ _).2.2.2.1⟩,?_⟩
  let N (n : ℕ) := spanningSets μ n \ ⋃ k, C n k
  have hN (n : ℕ) : μ (N n) = 0 := by
    have hErr (k : ℕ) : μ (N n) ≤ ENNReal.ofReal (1/(k+1:ℝ)) :=
      (measure_mono (sdiff_subset_sdiff_right (subset_iUnion _ k))).trans ((h n k).2.2.2.2.2)
    by_contra hz
    have ht : μ (N n) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hErr 0)
    let q := (μ (N n)).toReal
    have qp : 0<q := ENNReal.toReal_pos hz ht
    obtain ⟨k,hk⟩ := exists_nat_gt (1/q)
    have hh : 1/(k+1:ℝ)<q := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ)<k+1)).2
      have hk' := (div_lt_iff₀ qp).1 hk
      linarith
    have hT := ENNReal.ofReal_lt_ofReal_iff qp |>.2 hh
    rw [ENNReal.ofReal_toReal ht] at hT
    exact (not_le_of_gt hT) (hErr k)
  apply measure_mono_null _ (measure_iUnion_null hN)
  intro x hx
  have he : x∈⋃ n, spanningSets μ n := by rw [iUnion_spanningSets]; exact mem_univ _
  obtain ⟨n,hn⟩ := mem_iUnion.1 he
  exact mem_iUnion.2 ⟨n,hn,fun hc => by
    obtain ⟨k,hk⟩ := mem_iUnion.1 hc
    apply hx
    exact mem_iUnion.2 ⟨Nat.pair n k,by simpa only [B,Nat.unpair_pair] using hk⟩⟩

theorem finite_patches_iff_localized_crossing_vanishes {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (mAct : Measurable (fun w : G×X => w.1 • w.2)) (μ : Measure X) [SigmaFinite μ] :
    HasFiniteExpansionPatches (G:=G) μ ↔ HasVanishingLocalCrossing (G:=G) μ :=
  ⟨fun h _ m f ε ep => localized_crossing_vanishes_of_patches mAct μ h m f ε ep,
    finite_patches_of_localized_crossing_vanishes mAct μ⟩

#print axioms finite_patches_iff_localized_crossing_vanishes

open InvariantsUniversality.Transport.Frontier
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SpatialCharts
open InvariantsUniversality.Transport.OddCorrection

structure LocalInvolution {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    (μ : Measure X) (U : Set G) where
  run : X → X
  pmp : MeasurePreserving run μ μ
  involutiveAE : ∀ᵐ x ∂μ, run (run x)=x
  localAE : ∀ᵐ x ∂μ, ∃ g∈U,g • x=run x

noncomputable def localInvolutionMass {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] (μ : Measure X) (U : Set G) (A : Set X) : ℝ≥0∞ :=
  ⨆ T : LocalInvolution μ U, μ {x | x∈A ∧ T.run x∉A}

def HasVanishingInvolutionCrossing {G X : Type*}
    [Group G] [TopologicalSpace G] [MulAction G X] [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ A : Set X, MeasurableSet A → μ A≠∞ → ∀ ε : ℝ, 0<ε →
    ∃ U : Set G, IsOpen U ∧ (1:G)∈U ∧ (∀ g∈U,g⁻¹∈U) ∧ localInvolutionMass μ U A ≤ ENNReal.ofReal ε

private theorem all_measurable_returns_null {G X : Type*}
    [Group G] [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (μ : Measure X) {B : Set X} (mB : MeasurableSet B) {g : G}
    (mg : Measurable (fun x : X => g • x))
    (hNo : ¬∃ C : Set X, MeasurableSet C ∧ 0 < μ C ∧ C ⊆ B ∧
        (fun x => g • x) '' C ⊆ B ∧ Disjoint C ((fun x => g • x) '' C)) :
    μ {x | x∈B ∧ g • x∈B ∧ g • x≠x}=0 := by
  let D := {x | x∈B ∧ g • x∈B ∧ g • x≠x}
  let b := MeasurableSpace.mapNatBool X
  have mb := MeasurableSpace.measurable_mapNatBool X
  have bj := MeasurableSpace.injective_mapNatBool X
  let C (i : ℕ × Bool) := {x | x∈B ∧ g • x∈B ∧ b x i.1=i.2 ∧ b (g • x) i.1≠i.2}
  have mC (i : ℕ × Bool) : MeasurableSet (C i) := mB.inter ((mg mB).inter
    ((measurableSet_eq_fun ((measurable_pi_apply i.1).comp mb) measurable_const).inter
      (measurableSet_eq_fun (((measurable_pi_apply i.1).comp mb).comp mg) measurable_const).compl))
  have e : D = ⋃ i, C i := by
    ext x
    constructor
    · rintro ⟨hx,hgx,hne⟩
      obtain ⟨i,hi⟩ : ∃ i, b (g • x) i ≠ b x i := by
        by_contra! h
        exact hne (bj (funext h))
      exact mem_iUnion.2 ⟨(i,b x i),hx,hgx,rfl,hi⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.1 hx
      exact ⟨hi.1,hi.2.1,fun h => hi.2.2.2 (h.symm ▸ hi.2.2.1)⟩
  change μ D = 0
  rw [e]
  apply measure_iUnion_null
  intro i
  by_contra n
  apply hNo
  refine ⟨C i,mC i,bot_lt_iff_ne_bot.mpr n,fun _ h => h.1,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hx.2.1
  · apply disjoint_left.2
    rintro _ hx ⟨z,hz,rfl⟩
    exact hz.2.2.2 hx.2.2.1

private theorem localized_dense_move {G X Γ : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] [Group Γ] (φ : Γ →* G) (hφ : Dense (range φ))
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    (x : X) (hN : ¬ IsOpen (MulAction.stabilizer G x : Set G))
    (W : Set G) (oW : IsOpen W) (eW : (1:G)∈W) :
    ∃ g : Γ, φ g∈W ∧ φ g • x ≠ x := by
  obtain ⟨M⟩ := borel_action_compact_continuous_realization mAct
  let _ := M.topology
  let _ := @borel M.Space M.topology
  let _ := M.action
  let _ := M.polish
  let _ := M.continuousAction
  let C := W ∩ (fun g : G => g • M.embed x) ⁻¹' ({M.embed x} : Set M.Space)ᶜ
  have oC : IsOpen C :=
    oW.inter (isClosed_singleton.isOpen_compl.preimage (continuous_id.smul continuous_const))
  have hC : C.Nonempty := by
    by_contra h
    apply hN
    apply (MulAction.stabilizer G x).isOpen_of_mem_nhds
    refine mem_of_superset (oW.mem_nhds eW) ?_
    intro g hg
    by_contra ne
    apply h
    exact ⟨g,hg,fun hEq => ne (M.embedding.injective ((M.equivariant g x).trans hEq))⟩
  obtain ⟨g,hg,⟨γ,eγ⟩⟩ := hφ.inter_open_nonempty C oC hC
  subst g
  exact ⟨γ,hg.1,fun h => hg.2 ((M.equivariant (φ γ) x).symm.trans (congrArg M.embed h))⟩

private theorem pick_symmetric_inside_return_window {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {U V : Set G} (oU : IsOpen U) (eU : (1:G)∈U) (oV : IsOpen V) (eV : (1:G)∈V) :
    ∃ W : Set G, IsOpen W ∧ (1:G)∈W ∧ W⊆U ∧ W⊆V ∧
      (∀ g∈W,g⁻¹∈W) ∧ (∀ a∈W,∀ b∈W,a⁻¹*b∈V) := by
  obtain ⟨P,oP,eP,hP⟩ := exists_open_nhds_one_split (oV.mem_nhds eV)
  let H := P ∩ U
  let W := H ∩ (fun g : G => g⁻¹) ⁻¹' H
  have oH : IsOpen H := oP.inter oU
  have eH : (1:G)∈H := ⟨eP,eU⟩
  refine ⟨W,oH.inter (oH.preimage continuous_inv),⟨eH,by simp only [mem_preimage, inv_one]; exact eH⟩,
    (fun _ h => h.1.2),(fun g h => ?_), (fun g h => ?_),fun a ha b hb => hP _ ha.2.1 _ hb.1.1⟩
  · simpa only [one_mul] using hP 1 eP g h.1.1
  · exact ⟨h.2,show g⁻¹⁻¹∈H from by rw [inv_inv]; exact h.1⟩

/-- Failure of an allowed return through a fixed open neighborhood
gives maximal crossing on the same positive finite Borel set in
EVERY identity neighborhood. The witness is a physical involution. -/
theorem no_pair_forces_uniform_involution_crossing {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    (μ : Measure X) (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {B : Set X} (mB : MeasurableSet B) (pB : 0<μ B)
    (hN : ∀ x∈B, ¬ IsOpen (MulAction.stabilizer G x : Set G))
    {V : Set G} (oV : IsOpen V) (eV : (1:G)∈V)
    (noPair : ¬ ∃ k∈V, ∃ C : Set X, MeasurableSet C ∧ 0<μ C ∧ C⊆B ∧
      (fun x => k • x) '' C⊆B ∧ Disjoint C ((fun x => k • x) '' C))
    {U : Set G} (oU : IsOpen U) (eU : (1:G)∈U) :
    μ B ≤ localInvolutionMass μ U B := by
  classical
  obtain ⟨W,oW,eW,hWU,hWV,sW,subW⟩ := pick_symmetric_inside_return_window oU eU oV eV
  obtain ⟨Γ,gΓ,cΓ,φ,hφ⟩ := dense_countable_translator_hom (G:=G)
  let _ := gΓ
  let _ := cΓ
  let D (γ : Γ) := if φ γ∈V then {x | x∈B ∧ φ γ • x∈B ∧ φ γ • x≠x} else ∅
  have mγ (γ : Γ) : Measurable (fun x : X => φ γ • x) := (hμ _).measurable
  have mD (γ : Γ) : MeasurableSet (D γ) := by
    dsimp [D]
    split
    · exact mB.inter (((mγ _) mB).inter (measurableSet_eq_fun (mγ _) measurable_id).compl)
    · exact MeasurableSet.empty
  have hD (γ : Γ) : μ (D γ)=0 := by
    dsimp [D]
    split
    · rename_i h
      exact all_measurable_returns_null μ mB (mγ γ) (fun he => noPair ⟨φ γ,h,he⟩)
    · exact measure_empty
  let B₀ := B \ ⋃ γ, D γ
  have mB₀ : MeasurableSet B₀ := mB.diff (MeasurableSet.iUnion mD)
  have hBzero : μ B₀=μ B := measure_sdiff_null (measure_iUnion_null hD)
  have hNoReturn (x : X) (hx : x∈B₀) (γ : Γ) (hg : φ γ∈V) (hOld : φ γ • x∈B) : φ γ • x=x := by
    by_contra nh
    apply hx.2
    exact mem_iUnion.2 ⟨γ, by rw [show D γ = _ from ite_eq_left hg]; exact ⟨hx.1,hOld,nh⟩⟩
  obtain ⟨a,ha⟩ := exists_surjective_nat Γ
  let can (x : B₀) (n : ℕ) := φ (a n) ∈ W ∧ φ (a n) • x.val ≠ x.val
  have canB (x : B₀) : ∃ n, can x n := by
    obtain ⟨γ,hγ,hMove⟩ := localized_dense_move φ hφ mAct x.val (hN x.val x.property.1) W oW eW
    obtain ⟨i,rfl⟩ := ha γ
    exact ⟨i,hγ,hMove⟩
  let idx (x : B₀) := Nat.find (canB x)
  have midx : Measurable idx := by
    apply measurable_find
    intro n
    let P := {x : B₀ | φ (a n) • x.val ≠ x.val}
    by_cases h : φ (a n) ∈ W
    · have e : {x | can x n}=P := by ext x; simp only [can,h,true_and,P,mem_ofPred_eq]
      rw [e]
      exact (measurableSet_eq_fun ((mγ _).comp measurable_subtype_coe) measurable_subtype_coe).compl
    · have e : {x | can x n}=∅ := by ext x; simp [can,h]
      rw [e]
      exact MeasurableSet.empty
  let move (x : B₀) := φ (a (idx x)) • x.val
  have mm : Measurable move := mAct.comp (((measurable_of_countable (fun n => φ (a n))).comp midx).prodMk measurable_subtype_coe)
  have hc (x : B₀) : φ (a (idx x))∈W ∧ move x≠x.val := Nat.find_spec (canB x)
  have hOut (x : B₀) : move x∉B :=
    fun h => (hc x).2 (hNoReturn x.val x.property (a (idx x)) (hWV (hc x).1) h)
  have hi : Injective move := by
    intro x y he
    let γ := (a (idx y))⁻¹*(a (idx x))
    have hmγ : φ γ∈V := by
      dsimp [γ]
      rw [map_mul,map_inv]
      exact subW _ (hc y).1 _ (hc x).1
    have hEq : φ γ • x.val=y.val := by
      dsimp [γ]
      rw [map_mul,map_inv,mul_smul,show φ (a (idx x)) • x.val=move y from he]
      exact inv_smul_smul _ _
    apply Subtype.ext
    apply ((hNoReturn x.val x.property γ hmγ (hEq.symm ▸ y.property.1)).symm.trans hEq)
  let I := range move
  let _ := mB₀.standardBorel
  have em : MeasurableEmbedding move := mm.measurableEmbedding hi
  have mI : MeasurableSet I := em.measurableSet_range
  have mdis : Disjoint B₀ I := disjoint_left.2 (by rintro _ hx ⟨z,rfl⟩; exact hOut z hx.1)
  have filled : Nonempty B₀ := by
    have hNz : B₀.Nonempty := by
      by_contra! hh
      have hh0 : μ B = 0 := hBzero.symm.trans (by rw [hh,measure_empty])
      rw [hh0] at pB
      exact (lt_irrefl _ pB).elim
    exact ⟨⟨hNz.choose,hNz.choose_spec⟩⟩
  let read := Function.extend move id (fun _ => Classical.choice filled)
  have mR : Measurable read := em.measurable_extend measurable_id measurable_const
  have hRead (x : B₀) : read (move x)=x := hi.extend_apply _ _ _
  have hMove (y : X) (hy : y∈I) : move (read y)=y := by
    obtain ⟨x,rfl⟩ := hy
    rw [hRead]
  let t (x : X) := if h : x∈B₀ then move ⟨x,h⟩ else if x∈I then (read x).val else x
  have mt : Measurable t :=
    Measurable.dite mm ((Measurable.ite mI (measurable_subtype_coe.comp mR) measurable_id).comp measurable_subtype_coe) mB₀
  have tB (x : B₀) : t x.val=move x := dite_eq_left x.property
  have tI (x : X) (hx : x∈I) : t x=(read x).val := by
    rw [show t x = _ from dite_eq_right (fun h => disjoint_left.1 mdis h hx),ite_eq_left hx]
  have tOut (x : X) (h₁ : x∉B₀) (h₂ : x∉I) : t x=x := by simp [t,h₁,h₂]
  have htI : Involutive t := by
    intro x
    by_cases hx : x∈B₀
    · rw [tB ⟨x,hx⟩,tI _ (mem_range_self ⟨x,hx⟩),hRead]
    · by_cases hI : x∈I
      · rw [tI x hI,tB (read x),hMove x hI]
      · rw [tOut x hx hI,tOut x hx hI]
  let _ : MulAction Γ X := MulAction.compHom X φ
  have hOrbit (x : X) : PhysicalOrbit (G:=Γ) x (t x) := by
    by_cases hx : x∈B₀
    · exact ⟨a (idx ⟨x,hx⟩),tB ⟨x,hx⟩⟩
    · by_cases hI : x∈I
      · refine ⟨(a (idx (read x)))⁻¹,?_⟩
        rw [tI x hI]
        change (read x).val = φ ((a (idx (read x)))⁻¹) • x
        rw [map_inv]
        exact (inv_smul_smul (φ (a (idx (read x)))) (read x).val).symm.trans
          (congrArg (fun y : X => (φ (a (idx (read x))))⁻¹ • y) (hMove x hI))
      · exact ⟨1,(tOut x hx hI).trans (one_smul Γ x).symm⟩
  have pt : MeasurePreserving t μ μ :=
    countable_orbit_borel_bijection_preserves μ mγ (fun γ => (hμ (φ γ)).map_eq) t mt htI.bijective hOrbit
  have loc (x : X) : ∃ g∈U,g • x=t x := by
    by_cases hx : x∈B₀
    · exact ⟨φ (a (idx ⟨x,hx⟩)),hWU (hc ⟨x,hx⟩).1,(tB ⟨x,hx⟩).symm⟩
    · by_cases hI : x∈I
      · refine ⟨(φ (a (idx (read x))))⁻¹,hWU (sW _ (hc (read x)).1),?_⟩
        rw [tI x hI]
        have eq := hMove x hI
        change φ (a (idx (read x))) • (read x).val=x at eq
        exact (congrArg (fun y : X => (φ (a (idx (read x))))⁻¹ • y) eq.symm).trans
          (inv_smul_smul _ _)
      · exact ⟨1,eU,(one_smul G x).trans (tOut x hx hI).symm⟩
  let T : LocalInvolution μ U := ⟨t,pt,ae_of_all _ htI,ae_of_all _ loc⟩
  calc
    μ B = μ B₀ := hBzero.symm
    _ ≤ μ {x | x∈B ∧ T.run x∉B} := measure_mono fun x hx =>
      ⟨hx.1,by change t x∉B; rw [tB ⟨x,hx⟩]; exact hOut _⟩
    _ ≤ localInvolutionMass μ U B := le_iSup (fun Q : LocalInvolution μ U => μ {x | x∈B ∧ Q.run x∉B}) T

#print axioms no_pair_forces_uniform_involution_crossing



/-- Failure of the pairing is already excluded by literal (1).
There are no common-null-domain hypotheses on the quantified tests. -/
theorem vanishing_involution_crossing_forces_pairing {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    (μ : Measure X) (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (hSmall : HasVanishingInvolutionCrossing (G:=G) μ) :
    LocalPairingOn (G:=G) μ {x | ¬ IsOpen (MulAction.stabilizer G x : Set G)} := by
  unfold LocalPairingOn
  intro B mB hB hFinite pB V oV eV
  by_contra hNo
  let ε := (μ B).toReal / 2
  have ep : 0<ε := half_pos (ENNReal.toReal_pos pB.ne' hFinite)
  obtain ⟨U,oU,eU,_,hU⟩ := hSmall B mB hFinite ε ep
  have hBig := no_pair_forces_uniform_involution_crossing mAct μ hμ mB pB
    (fun x hx => hB hx) oV eV hNo oU eU
  have hLt : ENNReal.ofReal ε < μ B := by
    have hpos := ENNReal.toReal_pos pB.ne' hFinite
    calc
      _ < ENNReal.ofReal (μ B).toReal := (ENNReal.ofReal_lt_ofReal_iff hpos).2 (by dsimp [ε]; linarith)
      _ = _ := ENNReal.ofReal_toReal hFinite
  exact (not_le_of_gt hLt) (hBig.trans hU)

#print axioms vanishing_involution_crossing_forces_pairing



/-- The literal involution crossing score is supplied by the graph
subplan, with no countability, pairing or window assumption. -/
theorem local_involution_mass_le_crossing {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) (U : Set G) {A : Set X} (mA : MeasurableSet A) :
    localInvolutionMass μ U A ≤ crossingMass μ U A := by
  refine iSup_le fun T => ?_
  let C := {x | x∈A ∧ T.run x∉A}
  have mC : MeasurableSet C := mA.inter (T.pmp.measurable mA).compl
  let f (x : X) := (x,T.run x)
  have mf : Measurable f := measurable_id.prodMk T.pmp.measurable
  let q := (μ.restrict C).map f
  have qx : q.fst ≤ μ := by
    change ((μ.restrict C).map f).map Prod.fst≤_
    rw [Measure.map_map measurable_fst mf]
    change (μ.restrict C).map id ≤ μ
    rw [Measure.map_id]
    exact Measure.restrict_le_self
  have qy : q.snd ≤ μ := by
    change ((μ.restrict C).map f).map Prod.snd≤_
    rw [Measure.map_map measurable_snd mf]
    exact (Measure.map_mono Measure.restrict_le_self T.pmp.measurable).trans_eq T.pmp.map_eq
  have qc : ∀ᵐ z ∂q,z∈crossingRelation U A := by
    have e : MeasurableEmbedding f := mf.measurableEmbedding (fun _ _ h => congrArg Prod.fst h)
    apply e.ae_map_iff.2
    filter_upwards [ae_restrict_mem mC, T.localAE.filter_mono
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le] with x hx hl
    exact ⟨hx.1,hx.2,hl⟩
  have hq : q univ=μ C := by
    rw [show q=(μ.restrict C).map f from rfl,Measure.map_apply mf MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ]
  rw [← hq]
  exact le_iSup (fun P : PhysicalFeasiblePlan μ μ (crossingRelation U A) => P.law univ) ⟨q,qx,qy,qc⟩

/-- Oriented mass equals one half of the modulo-null symmetric
difference, for every actual representative of an AE involution. -/
theorem involution_score_half_symmDiff {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] (μ : Measure X) {U : Set G} (T : LocalInvolution μ U)
    {A : Set X} (mA : MeasurableSet A) :
    μ {x | x∈A ∧ T.run x∉A} = (2:ℝ≥0∞)⁻¹ * μ ((T.run ⁻¹' A) ∆ A) := by
  let C := {x | x∈A ∧ T.run x∉A}
  let D := {x | x∉A ∧ T.run x∈A}
  have mC : MeasurableSet C := mA.inter (T.pmp.measurable mA).compl
  have mD : MeasurableSet D := mA.compl.inter (T.pmp.measurable mA)
  have hE : T.run ⁻¹' C =ᵐ[μ] D := by
    filter_upwards [T.involutiveAE] with x hx
    apply propext
    change (T.run x∈A ∧ T.run (T.run x)∉A) ↔ (x∉A ∧ T.run x∈A)
    rw [hx,and_comm]
  have hM : μ D=μ C := by
    rw [← measure_congr hE,← Measure.map_apply T.pmp.measurable mC,T.pmp.map_eq]
  have eq : (T.run ⁻¹' A) ∆ A=C∪D := by
    ext x
    simp only [Set.mem_symmDiff,mem_preimage,mem_union,C,D,mem_ofPred_eq]
    tauto
  have hDis : Disjoint C D := disjoint_left.2 (fun _ hx hy => hy.1 hx.1)
  change μ C = _
  rw [eq,measure_union hDis mD,hM,← two_mul,← mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]

#print axioms local_involution_mass_le_crossing
#print axioms involution_score_half_symmDiff



section SymmetricCrossingLaw

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableEq X]

def oriented (A : Set X) (p : X×X) : Prop := p.1∈A ∧ p.2∉A

omit [MeasurableEq X] in
private theorem measurableSet_oriented (A : Set X) (mA : MeasurableSet A) :
    MeasurableSet {z : X×X | oriented A z} :=
  (mA.preimage measurable_fst).inter (mA.compl.preimage measurable_snd)

/-- Symmetrize the physical oriented joint law with coefficient one, 
as the two true oriented marginals live on opposite Borel sides. -/
theorem symmetric_pair_law_from_local_crossing
    (μ : Measure X) [SigmaFinite μ] {A : Set X} (mA : MeasurableSet A)
    {U : Set G} (sU : ∀ g∈U,g⁻¹∈U) (q : Measure (X×X)) [IsFiniteMeasure q]
    (hx : q.fst≤μ) (hy : q.snd≤μ) (hQ : ∀ᵐ z ∂q,z∈crossingRelation U A) :
    ∃ ρ : Measure (X×X), ρ.fst=μ ∧
      ρ.map (Prod.swap : X×X→X×X)=ρ ∧
      (∀ᵐ z ∂ρ,z.1=z.2 ∨
        ((z.1∈A ↔ z.2∉A) ∧ ∃ g∈U,g • z.1=z.2)) ∧
      ρ {z | oriented A z}=q univ := by
  let s : X×X→X×X := Prod.swap
  let Q := q+q.map s
  have qs : Q.map s=Q := by
    rw [show Q=q+q.map s from rfl,Measure.map_add _ _ measurable_swap,Measure.map_map measurable_swap measurable_swap]
    change q.map s+q.map id=q+q.map s
    rw [Measure.map_id,add_comm]
  have qF : Q.fst=q.fst+q.snd := by
    rw [show Q=q+q.map s from rfl,Measure.fst_add]
    change q.fst+(q.map s).map Prod.fst=q.fst+q.map Prod.snd
    rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  have hXA : ∀ᵐ x ∂q.fst,x∈A :=
    (ae_map_iff measurable_fst.aemeasurable mA).2 (hQ.mono fun _ hz => hz.1)
  have hYA : ∀ᵐ y ∂q.snd,y∈Aᶜ :=
    (ae_map_iff measurable_snd.aemeasurable mA.compl).2 (hQ.mono fun _ hz => hz.2.1)
  have hMarg : Q.fst≤μ := by
    rw [qF]
    conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hXA,← Measure.restrict_eq_self_of_ae_mem hYA]
    exact (add_le_add (Measure.restrict_mono_measure hx _) (Measure.restrict_mono_measure hy _)).trans_eq
      (Measure.restrict_add_restrict_compl mA)
  let _ : IsFiniteMeasure Q := inferInstanceAs (IsFiniteMeasure (q+q.map s))
  let _ : IsFiniteMeasure Q.fst := Measure.isFiniteMeasure_map Q Prod.fst
  let d := μ-Q.fst
  let diag (x : X) := (x,x)
  have md : Measurable diag := measurable_id.prodMk measurable_id
  let ρ := Q+d.map diag
  have hρf : ρ.fst=μ := by
    change (Q+d.map diag).fst=_
    rw [Measure.fst_add,show (d.map diag).fst=d from by
      change (d.map diag).map Prod.fst=d
      rw [Measure.map_map measurable_fst md]
      exact Measure.map_id,
      add_comm,Measure.sub_add_cancel_of_le hMarg]
  have hρs : ρ.map s=ρ := by
    rw [show ρ=Q+d.map diag from rfl,Measure.map_add _ _ measurable_swap,qs,Measure.map_map measurable_swap md]
    rfl
  let D (z : X×X) := z.1=z.2 ∨ ((z.1∈A ↔ z.2∉A) ∧ ∃ g∈U,g • z.1=z.2)
  have hDQ : ∀ᵐ z ∂q,D z := hQ.mono fun _ hz => Or.inr ⟨⟨fun _ => hz.2.1,fun _ => hz.1⟩,hz.2.2⟩
  have hDS : ∀ᵐ z ∂q.map s,D z := by
    apply (MeasurableEquiv.prodComm : X×X ≃ᵐ X×X).measurableEmbedding.ae_map_iff.mpr
    filter_upwards [hQ] with z hz
    obtain ⟨g,hg,he⟩ := hz.2.2
    exact Or.inr ⟨⟨fun h => (hz.2.1 h).elim,fun h => (h hz.1).elim⟩,
      g⁻¹,sU g hg,by change g⁻¹ • z.2=z.1; rw [← he,inv_smul_smul]⟩
  have hDD : ∀ᵐ z ∂d.map diag,D z := by
    have hD : ∀ᵐ z ∂d.map diag,z.1=z.2 :=
      (ae_map_iff md.aemeasurable (measurableSet_eq_fun measurable_fst measurable_snd)).2 (ae_of_all _ fun _ => rfl)
    exact hD.mono fun _ hz => Or.inl hz
  refine ⟨ρ,hρf,hρs,ae_add_measure_iff.2 ⟨ae_add_measure_iff.2 ⟨hDQ,hDS⟩,hDD⟩,?_⟩
  have mP := measurableSet_oriented A mA
  have pq : q {z | oriented A z}=q univ :=
    measure_congr (hQ.mono (fun _ hz => propext ⟨fun _ => mem_univ _,fun _ => ⟨hz.1,hz.2.1⟩⟩))
  have ps : q.map s {z | oriented A z}=0 := by
    rw [Measure.map_apply measurable_swap mP]
    apply measure_mono_null _ (ae_iff.mp hQ)
    rintro z hz h
    exact h.2.1 hz.1
  have pt : (d.map diag) {z | oriented A z}=0 := by
    rw [Measure.map_apply md mP]
    have e : diag ⁻¹' {z | oriented A z}=∅ := eq_empty_iff_forall_notMem.mpr fun _ h => h.2 h.1
    rw [e,measure_empty]
  simp only [ρ,Q,Measure.add_apply,pq,ps,pt,add_zero]

end SymmetricCrossingLaw

#print axioms symmetric_pair_law_from_local_crossing



section OpenWindowRequests
variable {G X B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
  [MeasurableSpace B] [StandardBorelSpace B]

private noncomputable def crossingOrientation (A : Set X) (w : X×X) : X×X := by
  classical
  exact if w.1∈A then w else Prod.swap w

omit [StandardBorelSpace X] in
private theorem measurable_crossingOrientation {A : Set X} (mA : MeasurableSet A) :
    Measurable (crossingOrientation A) := by
  classical
  exact Measurable.ite (mA.preimage measurable_fst) measurable_id measurable_swap

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem crossingOrientation_swap {A : Set X} {w : X×X} (h : w.1∈A ↔ w.2∉A) :
    crossingOrientation A w.swap=crossingOrientation A w := by
  classical
  by_cases wA : w.1∈A
  · simp [crossingOrientation,wA,h.mp wA,Prod.swap_swap]
  · have hw : w.2∈A := Classical.byContradiction (fun k => wA (h.mpr k))
    simp [crossingOrientation,wA,hw]

omit [IsTopologicalGroup G] in
theorem borel_transporter_under_sigmaFinite_law {P : Type*}
    [MeasurableSpace P] [StandardBorelSpace P] (ρ : Measure P) [SigmaFinite ρ]
    {a b : P → X} (ma : Measurable a) (mb : Measurable b)
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    {S : Set (P×G)} (mS : MeasurableSet S) :
    ∃ f : P → G, Measurable f ∧
      ∀ᵐ x ∂ρ, (∃ g, (x,g)∈S ∧ g • a x=b x) → (x,f x)∈S ∧ f x • a x=b x := by
  obtain ⟨r,hFin,hAC,_⟩ := exists_isFiniteMeasure_absolutelyContinuous ρ
  let _ := hFin
  obtain ⟨f,mf,hf⟩ := borel_transporter_under_finite_law r ma mb mAct mS
  exact ⟨f,mf,hf.filter_mono hAC.ae_le⟩

omit [StandardBorelSpace B] in
set_option maxHeartbeats 3000000 in
/-- One pair of certified physical windows for each unordered
off-diagonal orbit pair, rather than arbitrary orientation-wise
choices which could be inconsistent on actual swap partners. -/
theorem crossing_windows_on_actual_unordered_pairs
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    (μ : Measure X) (η : Measure B) [SigmaFinite η]
    (Chart : TransferIso (η.prod (fair ℕ)) μ)
    {A : Set X} (mA : MeasurableSet A) {U : Set G} (oU : IsOpen U)
    (sU : ∀ g∈U,g⁻¹∈U) (ref : B → X)
    {b : B×Stream → G} (mb : Measurable b)
    (hB : ∀ᵐ z ∂η.prod (fair ℕ), Chart.toFun z=b z • ref z.1)
    (ρ : Measure (X×X)) [SigmaFinite ρ]
    (hFst : ρ.fst=μ) (hSnd : ρ.snd=μ)
    (hSym : ρ.map (Prod.swap : X×X→X×X)=ρ)
    (hGood : ∀ᵐ w ∂ρ,w.1=w.2 ∨
      ((w.1∈A ↔ w.2∉A) ∧ ∃ g∈U,g • w.1=w.2)) :
    ∃ req : X×X → ℕ, ∃ W : ℕ → Set (B×Stream),
      Measurable req ∧ (∀ n, MeasurableSet (W n)) ∧
      (∀ᵐ w ∂ρ, Chart.invFun w.1 ∈ W (req w)) ∧
      (∀ᵐ w ∂ρ, ∀ z z' : B×Stream,
        w.1≠w.2 →
        z.1=(Chart.invFun w.1).1 → z'.1=(Chart.invFun w.2).1 →
        z∈W (req w) → z'∈W (req w.swap) →
        Chart.toFun z=b z • ref z.1 → Chart.toFun z'=b z' • ref z'.1 →
        ∃ g∈U,g • Chart.toFun z=Chart.toFun z') := by
  classical
  let o := crossingOrientation A
  have mo := measurable_crossingOrientation mA
  let x (w : X×X) := w.1
  let y (w : X×X) := w.2
  have mx : Measurable x := measurable_fst
  have my : Measurable y := measurable_snd
  let S : Set ((X×X)×G) := univ ×ˢ U
  obtain ⟨g,mg,hg⟩ := borel_transporter_under_sigmaFinite_law ρ mx my mAct
    (MeasurableSet.univ.prod oU.measurableSet : MeasurableSet S)
  let a (w : X×X) := b (Chart.invFun (x w))
  let c (w : X×X) := b (Chart.invFun (y w))
  have ma : Measurable a := mb.comp (Chart.invPreserving.measurable.comp mx)
  have mc : Measurable c := mb.comp (Chart.invPreserving.measurable.comp my)
  have hAct : ∀ᵐ w ∂ρ, w.1≠w.2 → g w∈U ∧ g w • x w=y w := by
    filter_upwards [hGood,hg] with w hw hg' hn
    obtain ⟨_,k,hk,hkEq⟩ := hw.resolve_left hn
    have h := hg' ⟨k,⟨mem_univ _,hk⟩,hkEq⟩
    exact ⟨h.1.2,h.2⟩
  obtain ⟨V,K,L,R,hO,idx,mi,hSafe⟩ := choose_borel_two_endpoint_windows (fun _ => U) (fun _ => oU)
    ma mc mg (measurable_const : Measurable (fun _ : X×X => 0))
  let side (w : X×X) := if w.1∈A then 0 else 1
  let label (w : X×X) := if w.1=w.2 then 0 else (Nat.pair (idx (o w)) (side w))+1
  let W (n : ℕ) : Set (B×Stream) := if n=0 then univ else
    if ((Nat.unpair (n-1)).2=0) then b ⁻¹' L (Nat.unpair (n-1)).1 else b ⁻¹' R (Nat.unpair (n-1)).1
  have mSide : Measurable side := Measurable.ite (mA.preimage measurable_fst) measurable_const measurable_const
  have ml : Measurable label :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const
      ((measurable_of_countable (fun p : ℕ×ℕ => Nat.pair p.1 p.2 + 1)).comp ((mi.comp mo).prodMk mSide))
  have cal : ∀ᵐ x ∂μ, x=b (Chart.invFun x) • ref (Chart.invFun x).1 := by
    filter_upwards [Chart.rightInv, ae_transport_preserving Chart.invPreserving hB] with x hx hp
    exact hx.symm.trans hp
  have first : MeasurePreserving Prod.fst ρ μ := ⟨measurable_fst,hFst⟩
  have last : MeasurePreserving Prod.snd ρ μ := ⟨measurable_snd,hSnd⟩
  have sh : MeasurePreserving (Prod.swap : X×X→X×X) ρ ρ := ⟨measurable_swap,hSym⟩
  let Qualified (w : X×X) :=
    w.1≠w.2 → a w∈L (idx w) ∧ c w∈R (idx w) ∧
      ∀ a' ∈ L (idx w), ∀ c'∈R (idx w),
      ∃ h∈U, h • (a' • ref (Chart.invFun w.1).1) = c' • ref (Chart.invFun w.2).1
  have hQual : ∀ᵐ w ∂ρ, Qualified w := by
    filter_upwards [hAct,ae_transport_preserving first cal,ae_transport_preserving last cal] with w hg' hx hy hn
    rcases hg' hn with ⟨hgU,hMove⟩
    rcases hSafe w hgU with ⟨hgK,haL,hcR,hSafe,hL,hR⟩
    refine ⟨haL,hcR,fun a' ha' c' hc' => ?_⟩
    exact transfer_two_endpoint_displacement hSafe hL hR hgK haL ha' hcR hc'
      (by change g w • w.1=w.2 at hMove; rw [← hx,← hy]; exact hMove)
  have hOrient : ∀ᵐ w ∂ρ, Qualified (o w) := by
    filter_upwards [hQual,ae_transport_preserving sh hQual] with w h₁ h₂
    by_cases ha : w.1∈A
    · simpa [o,crossingOrientation,ha] using h₁
    · simpa [o,crossingOrientation,ha] using h₂
  have labelL (w : X×X) (h₁ : w.1≠w.2) (hA : w.1∈A) :
      W (label w)=b ⁻¹' L (idx (o w)) := by simp [W,label,h₁,side,hA,Nat.unpair_pair]
  have labelR (w : X×X) (h₁ : w.1≠w.2) (hA : w.1∉A) :
      W (label w)=b ⁻¹' R (idx (o w)) := by simp [W,label,h₁,side,hA,Nat.unpair_pair]
  refine ⟨label,W,ml,fun n => ?_,?_,?_⟩
  · dsimp [W]
    split
    · exact MeasurableSet.univ
    · split
      · exact mb (hO _).2.2.1.measurableSet
      · exact mb (hO _).2.2.2.measurableSet
  · filter_upwards [hOrient] with w h
    by_cases he : w.1=w.2
    · simp [label,W,he]
    · by_cases ha : w.1∈A
      · rw [labelL w he ha]
        have hh : o w=w := by change (if w.1∈A then w else w.swap)=w; rw [ite_eq_left ha]
        have hp := (h (hh.symm ▸ he)).1
        change b (Chart.invFun (o w).1) ∈ L (idx (o w)) at hp
        change b (Chart.invFun w.1) ∈ L (idx (o w))
        rw [hh]
        rwa [hh] at hp
      · rw [labelR w he ha]
        have hh : o w=w.swap := by change (if w.1∈A then w else w.swap)=w.swap; rw [ite_eq_right ha]
        have hp := (h (hh.symm ▸ Ne.symm he)).2.1
        change b (Chart.invFun (o w).2) ∈ R (idx (o w)) at hp
        change b (Chart.invFun w.1) ∈ R (idx (o w))
        rw [hh]
        rwa [hh] at hp
  · filter_upwards [hOrient,hGood] with w h hw z z' hn hz h'z hL hR hc hc'
    have ho := (hw.resolve_left hn).1
    have he := crossingOrientation_swap ho
    change o w.swap=o w at he
    by_cases ha : w.1∈A
    · have hb := ho.mp ha
      rw [labelL w hn ha] at hL
      rw [labelR _ hn.symm hb,he] at hR
      have eq : o w=w := by change (if w.1∈A then w else w.swap)=w; rw [ite_eq_left ha]
      have h := (h (eq.symm ▸ hn)).2.2 (b z) hL (b z') hR
      rw [hc,hc',hz,h'z]
      rwa [eq] at h
    · have hb : w.2∈A := Classical.byContradiction (fun h => ha (ho.mpr h))
      rw [labelR w hn ha] at hL
      rw [labelL _ hn.symm hb,he] at hR
      have eq : o w=w.swap := by change (if w.1∈A then w else w.swap)=w.swap; rw [ite_eq_right ha]
      obtain ⟨g',hg',he'⟩ := (h (eq.symm ▸ hn.symm)).2.2 (b z') hR (b z) hL
      rw [eq] at he'
      refine ⟨g'⁻¹,sU _ hg',?_⟩
      change g' • (b z' • ref (Chart.invFun w.2).1)=b z • ref (Chart.invFun w.1).1 at he'
      rw [hc,hc',hz,h'z,← he',inv_smul_smul]

end OpenWindowRequests



section ExactLocalReplay
variable {G X B : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X]
  [MulAction G X] [Nonempty X] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]

set_option maxHeartbeats 3300000 in
theorem replay_symmetric_crossings_inside_open_window
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    (μ : Measure X) [SigmaFinite μ] (η : Measure B) [SigmaFinite η]
    (Chart : TransferIso (η.prod (fair ℕ)) μ)
    {A : Set X} (mA : MeasurableSet A)
    {U : Set G} (oU : IsOpen U) (eU : (1:G)∈U) (sU : ∀ g∈U,g⁻¹∈U)
    (ref : B → X) (mRef : Measurable ref)
    (hRef : ∀ᵐ z ∂η.prod (fair ℕ), ∃ g : G, g • ref z.1 = Chart.toFun z)
    (ρ : Measure (X×X)) (hFst : ρ.fst=μ)
    (hSym : ρ.map (Prod.swap : X×X→X×X)=ρ)
    (hGood : ∀ᵐ w ∂ρ,w.1=w.2 ∨
      ((w.1∈A ↔ w.2∉A) ∧ ∃ g∈U,g • w.1=w.2)) :
    ∃ T : LocalInvolution μ U, μ {x | x∈A ∧ T.run x∉A} = ρ {z | oriented A z} := by
  classical
  have sfρ : SigmaFinite ρ := by
    apply SigmaFinite.of_map ρ measurable_fst.aemeasurable
    change SigmaFinite ρ.fst
    rw [hFst]
    infer_instance
  let _ := sfρ
  have hSnd : ρ.snd=μ := by
    change ρ.map Prod.snd=μ
    rw [show ρ.map Prod.snd=(ρ.map (Prod.swap : X×X→X×X)).map Prod.fst from
      (Measure.map_map measurable_fst measurable_swap).symm,hSym]
    exact hFst
  obtain ⟨b,mb,hb⟩ := borel_transporter_under_sigmaFinite_law
    (η.prod (fair ℕ)) (mRef.comp measurable_fst) Chart.preserving.measurable mAct
    (MeasurableSet.univ : MeasurableSet (univ : Set ((B×Stream)×G)))
  have hCal : ∀ᵐ z ∂η.prod (fair ℕ), Chart.toFun z=b z • ref z.1 := by
    filter_upwards [hRef,hb] with z hz hp
    obtain ⟨g,hh⟩ := hz
    exact (hp ⟨g,mem_univ _,hh⟩).2.symm
  obtain ⟨ℓ,R,mℓ,mR,hReq,hW⟩ := crossing_windows_on_actual_unordered_pairs
    mAct μ η Chart mA oU sU ref mb hCal ρ hFst hSnd hSym hGood
  let W := X×X
  let H := W×Stream
  let ωlaw := ρ.prod (fair ℕ)
  let σ : H→H := Prod.map (Prod.swap : W→W) id
  have hpσ : MeasurePreserving σ ωlaw ωlaw := by
    refine ⟨measurable_swap.prodMap measurable_id,?_⟩
    rw [← Measure.map_prod_map ρ (fair ℕ) measurable_swap measurable_id,hSym,Measure.map_id]
  let Y (w : W) := Chart.invFun w.1
  have hY : MeasurePreserving Y ρ (η.prod (fair ℕ)) :=
    Chart.invPreserving.comp ⟨measurable_fst,hFst⟩
  let color (z : B×Stream) : ℕ := if Chart.toFun z∈A then 1 else 0
  have mc : Measurable color := Measurable.ite (Chart.preserving.measurable mA) measurable_const measurable_const
  have hfp : MeasurePreserving Prod.fst ωlaw ρ := ⟨measurable_fst,by
    change (ρ.prod (fair ℕ)).map Prod.fst=ρ
    rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  let pairLaw : ℕ → Measure (H×H) := fun _ => 0
  let pointLaw : ℕ → Measure H := fun _ => 0
  obtain ⟨J,hJ,_,_⟩ := transfer_all_visible_tests_sigmaFinite
    (I:=Unit) (K:=Unit) η ρ hY mc Chart.preserving.measurable
    (p:=fun _ => id) (fun _ => measurable_id) (E:=fun _ => univ) (fun _ => MeasurableSet.univ)
    (fun _ => ⟨fun _ => mem_univ _,fun _ => mem_univ _,fun _ _ => mem_univ _⟩)
    mℓ R mR hReq pairLaw pointLaw
    (fun _ => by simp [pairLaw,Measure.fst,Measure.snd,Measure.AbsolutelyContinuous.zero])
    (fun _ => Measure.AbsolutelyContinuous.zero _)
    (fun _ _ => Classical.choice ‹Nonempty X›) (fun _ => measurable_const)
    (fun _ => ∅) (fun _ => MeasurableSet.empty) (fun _ _ _ => measure_empty)
  let JX := J.trans Chart
  let t (x : X) := JX.toFun (σ (JX.invFun x))
  have mt : MeasurePreserving t μ μ := JX.preserving.comp (hpσ.comp JX.invPreserving)
  have hT : ∀ᵐ x ∂μ,t (t x)=x := by
    filter_upwards [JX.rightInv,ae_transport_preserving (hpσ.comp JX.invPreserving) JX.leftInv] with x hx he
    change JX.invFun (JX.toFun (σ (JX.invFun x)))=σ (JX.invFun x) at he
    change JX.toFun (σ (JX.invFun (JX.toFun (σ (JX.invFun x)))))=x
    rw [he,show σ (σ (JX.invFun x))=JX.invFun x from rfl,hx]
  have hNew : ∀ᵐ a ∂ωlaw, ∃ g∈U,g • JX.toFun a=JX.toFun (σ a) := by
    have hcJ := ae_transport_preserving J.preserving hCal
    filter_upwards [hJ,ae_transport_preserving hpσ hJ,hcJ,ae_transport_preserving hpσ hcJ,
      ae_transport_preserving hfp hW] with a h₁ h₂ hc hc' hwin
    by_cases h : a.1.1=a.1.2
    · have eq : σ a=a := Prod.ext (Prod.ext h.symm h) rfl
      exact ⟨1,eU,by rw [eq,one_smul]⟩
    · exact hwin (J.toFun a) (J.toFun (σ a)) h h₁.1 h₂.1 h₁.2.2 h₂.2.2 hc hc'
  have htL : ∀ᵐ x ∂μ,∃ g∈U,g • x=t x := by
    filter_upwards [JX.rightInv,ae_transport_preserving JX.invPreserving hNew] with x hx h
    change ∃ g∈U,g • (JX.toFun (JX.invFun x))=t x at h
    rwa [hx] at h
  let T : LocalInvolution μ U := ⟨t,mt,hT,htL⟩
  have oldRead : ∀ᵐ a ∂ωlaw, Chart.toFun (Y a.1)=a.1.1 :=
    ae_transport_preserving (MeasurePreserving.comp
      (show MeasurePreserving Prod.fst ρ μ from ⟨measurable_fst,hFst⟩) hfp) Chart.rightInv
  have toColor (z z' : B×Stream) (h : color z=color z') :
      (Chart.toFun z∈A ↔ Chart.toFun z'∈A) := by
    change (if Chart.toFun z∈A then 1 else 0)=(if Chart.toFun z'∈A then 1 else 0) at h
    by_cases e : Chart.toFun z∈A <;> by_cases e' : Chart.toFun z'∈A <;> simp_all
  have inA : ∀ᵐ a ∂ωlaw, JX.toFun a∈A ↔ a.1.1∈A := by
    filter_upwards [hJ,oldRead] with a h e
    have p := toColor _ _ h.2.1
    rw [e] at p
    exact p
  have rawEq : ∀ᵐ a ∂ωlaw, t (JX.toFun a)=JX.toFun (σ a) := by
    filter_upwards [JX.leftInv] with a e
    change JX.toFun (σ (JX.invFun (JX.toFun a)))=_
    rw [e]
  have hBoth : (JX.toFun ⁻¹' {x | x∈A ∧ t x∉A}) =ᵐ[ωlaw] (Prod.fst ⁻¹' {w | oriented A w}) := by
    filter_upwards [inA,ae_transport_preserving hpσ inA,rawEq] with a h₁ h₂ ht
    apply propext
    change (JX.toFun a∈A ∧ t (JX.toFun a)∉A) ↔ (a.1.1∈A ∧ a.1.2∉A)
    change JX.toFun (σ a)∈A ↔ a.1.2∈A at h₂
    rw [ht,h₁,h₂]
  refine ⟨T,?_⟩
  change μ {x | x∈A ∧ t x∉A} = _
  have mScore : MeasurableSet {x | x∈A ∧ t x∉A} := mA.inter (mt.measurable mA).compl
  rw [← JX.preserving.map_eq, Measure.map_apply JX.preserving.measurable mScore,measure_congr hBoth,
    ← Measure.map_apply measurable_fst (measurableSet_oriented A mA),hfp.map_eq]

end ExactLocalReplay

#print axioms replay_symmetric_crossings_inside_open_window



section ExactCrossingFromChart
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]

omit [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [StandardBorelSpace X] in
theorem sigmaFinite_local_chart_as_transferIso
    (μ : Measure X) [SigmaFinite μ] {V : Set G}
    (Q : LocalSpatialChart G X μ V) [Nonempty Q.base]
    (hConull : ∀ᵐ x ∂μ,x∈Q.carrier) :
    ∃ η : Measure Q.base, ∃ _ : SigmaFinite η, ∃ chart : TransferIso (η.prod (fair ℕ)) μ,
      ∀ z, chart.toFun z=(Q.equiv z).val := by
  let α : Measure Q.carrier := μ.comap Subtype.val
  let ζ := α.map Q.equiv.symm
  let η := ζ.fst
  have finη : SigmaFinite η := LocalSpatialChart.baseLaw_sigmaFinite Q
  let write : Q.base × Stream → X := Subtype.val ∘ Q.equiv
  have hWrite : MeasurableEmbedding write :=
    (MeasurableEmbedding.subtype_coe Q.measurableCarrier).comp Q.equiv.measurableEmbedding
  let default : Q.base × Stream := (Classical.choice ‹Nonempty Q.base›,fun _ => false)
  let read := Function.extend write id (fun _ => default)
  have hRead : Measurable read := hWrite.measurable_extend measurable_id measurable_const
  have hLeft (z : Q.base × Stream) : read (write z) = z := hWrite.injective.extend_apply _ _ z
  have hRight : ∀ᵐ x ∂μ, write (read x) = x := by
    refine hConull.mono fun x hx => ?_
    obtain ⟨z,hz⟩ := Q.equiv.surjective ⟨x,hx⟩
    have h' : write z = x := congrArg Subtype.val hz
    rw [← h',hLeft]
  have hζ : ζ = η.prod (fair ℕ) := Q.independentFair
  have hF : (η.prod (fair ℕ)).map write = μ := by
    calc
      _ = ζ.map write := congrArg (Measure.map write) hζ.symm
      _ = (ζ.map Q.equiv).map Subtype.val := (Measure.map_map measurable_subtype_coe Q.equiv.measurable).symm
      _ = α.map Subtype.val :=
        congrArg (Measure.map Subtype.val) (MeasurableEquiv.map_symm_map Q.equiv.symm)
      _ = μ := (map_comap_subtype_coe Q.measurableCarrier μ).trans
        (Measure.restrict_eq_self_of_ae_mem hConull)
  have hR : μ.map read = η.prod (fair ℕ) := by
    calc
      _ = ((η.prod (fair ℕ)).map write).map read := congrArg (Measure.map read) hF.symm
      _ = _ := by
        rw [Measure.map_map hRead hWrite.measurable]
        have he : read ∘ write = id := funext hLeft
        rw [he,Measure.map_id]
  exact ⟨η,finη,⟨write,read,⟨hWrite.measurable,hF⟩,⟨hRead,hR⟩,ae_of_all _ hLeft,hRight⟩,fun _ => rfl⟩

/-- Every feasible physical crossing plan is reproduced at its EXACT
mass for a diffuse sigma-finite sector with its literal local chart. -/
theorem every_crossing_mass_realized_on_diffuse_chart
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    (μ : Measure X) [SigmaFinite μ]
    {V : Set G} (Q : LocalSpatialChart G X μ V) (hConull : ∀ᵐ x ∂μ,x∈Q.carrier)
    {A : Set X} (mA : MeasurableSet A) (fA : μ A≠∞)
    {U : Set G} (oU : IsOpen U) (eU : (1:G)∈U) (sU : ∀ g∈U,g⁻¹∈U)
    (P : PhysicalFeasiblePlan μ μ (crossingRelation U A)) :
    ∃ T : LocalInvolution μ U, μ {x | x∈A ∧ T.run x∉A}=P.law univ := by
  classical
  have hMass : P.law univ ≤ μ A :=
    strip_cover_bounds_plan P.law μ μ A ∅ mA MeasurableSet.empty P.first P.second
      (P.carried.mono fun _ h => Or.inl h.1) |>.trans_eq (by rw [measure_empty,add_zero])
  let _ : IsFiniteMeasure P.law := ⟨hMass.trans_lt fA.lt_top⟩
  by_cases hz : P.law univ=0
  · let T : LocalInvolution μ U := ⟨id,MeasurePreserving.id μ,ae_of_all _ (fun _ => rfl),
        ae_of_all _ fun x => ⟨1,eU,one_smul G x⟩⟩
    refine ⟨T,?_⟩
    have eq : {x | x∈A ∧ T.run x∉A}=∅ := eq_empty_iff_forall_notMem.mpr fun x h => h.2 h.1
    rw [eq,measure_empty,hz]
  · have hMu : μ univ≠0 := by
      intro h0
      exact hz (bot_unique (hMass.trans ((measure_mono (subset_univ A)).trans_eq h0)))
    have hC : μ Q.carrier=μ univ := measure_congr (ae_eq_univ.2 hConull)
    have hn : Q.carrier.Nonempty := by
      by_contra! hn
      rw [hn,measure_empty] at hC
      exact hMu hC.symm
    let _ : Nonempty X := ⟨hn.choose⟩
    obtain ⟨z,_⟩ := Q.equiv.surjective ⟨hn.choose,hn.choose_spec⟩
    let _ : Nonempty Q.base := ⟨z.1⟩
    let _ : StandardBorelSpace Q.base := Q.measurableBase.standardBorel
    obtain ⟨η,hη,C,hCeq⟩ := sigmaFinite_local_chart_as_transferIso μ Q hConull
    let _ := hη
    have hh : ∀ᵐ z ∂η.prod (fair ℕ), ∃ g : G, g • z.1.val = C.toFun z := by
      apply ae_of_all
      intro z
      obtain ⟨g,_,h⟩ := Q.localOrbit z
      exact ⟨g,h.symm.trans (hCeq z).symm⟩
    obtain ⟨ρ,hρf,hρs,hD,hρM⟩ :=
      symmetric_pair_law_from_local_crossing μ mA sU P.law P.first P.second P.carried
    obtain ⟨T,hT⟩ := replay_symmetric_crossings_inside_open_window mAct μ η C mA oU eU sU
      Subtype.val measurable_subtype_coe hh ρ hρf hρs hD
    exact ⟨T,hT.trans hρM⟩

#print axioms every_crossing_mass_realized_on_diffuse_chart
end ExactCrossingFromChart



section CountablePhysicalCrossing
variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [Countable Γ]
  [MeasurableSpace X] [StandardBorelSpace X]

private def CountableCrossAllowed (D : Γ→Set X) (x y : X) : Prop :=
  ∃ γ, x∈D γ ∧ γ • x=y

private theorem measurableSet_countable_cross_allowed (D : Γ→Set X)
    (mD : ∀ γ, MeasurableSet (D γ)) (hm : ∀ γ : Γ, Measurable (fun x : X => γ • x)) :
    MeasurableSet {z : X×X | CountableCrossAllowed D z.1 z.2} := by
  have e : {z : X×X | CountableCrossAllowed D z.1 z.2} =
      ⋃ γ : Γ, (Prod.fst ⁻¹' D γ) ∩ {z | γ • z.1=z.2} := by
    ext z
    constructor
    · rintro ⟨g,hg,he⟩
      exact mem_iUnion.2 ⟨g,hg,he⟩
    · intro h
      obtain ⟨g,hg,he⟩ := mem_iUnion.1 h
      exact ⟨g,hg,he⟩
  rw [e]
  exact MeasurableSet.iUnion (fun i => (measurable_fst (mD i)).inter
    (measurableSet_eq_fun ((hm i).comp measurable_fst) measurable_snd))

private noncomputable def makeBipartiteCrossPath
    (μ : Measure X) (A B : Set X) (mA : MeasurableSet A)
    (D : Γ→Set X) (mD : ∀ γ, MeasurableSet (D γ))
    (hD₁ : ∀ γ, D γ⊆A) (hD₂ : ∀ γ, (fun x : X => γ • x) '' D γ⊆B)
    (hm : ∀ γ : Γ, Measurable (fun x : X => γ • x))
    (hp : ∀ γ : Γ, μ.map (fun x : X => γ • x)=μ)
    (BX : ℕ→Set X) (hBX : ∀ n, MeasurableSet (BX n))
    (K n : ℕ) (hn : n≤K) (p : OrbitSlotAddresses Γ n) :
    SlotPathType (μ.restrict A) (μ.restrict B) (CountableCrossAllowed D) K := by
  let L (i : Fin (n+1)) (x : X) := p.a i • x
  let R (i : Fin (n+1)) (x : X) := p.b i • x
  let C := A ∩ ⋂ i : Fin (n+1), L i ⁻¹' prefixAddressCell BX (p.xAddress i) ∩
    R i ⁻¹' prefixAddressCell BX (p.yAddress i) ∩ {x | CountableCrossAllowed D (L i x) (R i x)}
  have hLm (i : Fin (n+1)) : MeasurableEmbedding (L i) := orbitTranslator_measurableEmbedding hm (p.a i)
  have hRm (i : Fin (n+1)) : MeasurableEmbedding (R i) := orbitTranslator_measurableEmbedding hm (p.b i)
  have hCm : MeasurableSet C := mA.inter (MeasurableSet.iInter fun i =>
    (((hLm i).measurable (measurableSet_prefixAddressCell BX hBX _)).inter
      ((hRm i).measurable (measurableSet_prefixAddressCell BX hBX _))).inter
      (((hLm i).measurable.prodMk (hRm i).measurable) (measurableSet_countable_cross_allowed D mD hm)))
  have hCL (i : Fin (n+1)) (x : X) (hx : x∈C) : L i x∈prefixAddressCell BX (p.xAddress i) :=
    (mem_iInter.mp hx.2 i).1.1
  have hCR (i : Fin (n+1)) (x : X) (hx : x∈C) : R i x∈prefixAddressCell BX (p.yAddress i) :=
    (mem_iInter.mp hx.2 i).1.2
  have hF (i : Fin (n+1)) (x : X) (hx : x∈C) : CountableCrossAllowed D (L i x) (R i x) :=
    (mem_iInter.mp hx.2 i).2
  refine ⟨n,hn,C,hCm,L,R,hLm,hRm,?_,?_,?_,?_,fun x hx i => hF i x hx⟩
  · intro i j hij
    exact (different_addresses_disjoint BX (fun e => hij (p.xInj e))).mono
      (fun _ ⟨x,hx,e⟩ => e ▸ hCL i x hx) (fun _ ⟨x,hx,e⟩ => e ▸ hCL j x hx)
  · intro i j hij
    exact (different_addresses_disjoint BX (fun e => hij (p.yInj e))).mono
      (fun _ ⟨x,hx,e⟩ => e ▸ hCR i x hx) (fun _ ⟨x,hx,e⟩ => e ▸ hCR j x hx)
  · intro i S mS hS
    have hSA : S⊆A := hS.trans inter_subset_left
    have hLA : L i '' S⊆A := by
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨γ,hxγ,_⟩ := hF i x (hS hx)
      exact hD₁ γ hxγ
    rw [Measure.restrict_restrict_of_subset hLA,Measure.restrict_restrict_of_subset hSA]
    exact (restricted_embedding_map_eq μ μ (L i) (hLm i) (hp (p.a i)) S mS).symm
  · intro i S mS hS
    have hSA : S⊆A := hS.trans inter_subset_left
    have hRB : R i '' S⊆B := by
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨γ,hxγ,e⟩ := hF i x (hS hx)
      exact hD₂ γ ⟨L i x,hxγ,e⟩
    rw [Measure.restrict_restrict_of_subset hRB,Measure.restrict_restrict_of_subset hSA]
    exact (restricted_embedding_map_eq μ μ (R i) (hRm i) (hp (p.b i)) S mS).symm

private theorem complete_bipartite_cross_bank
    (μ : Measure X) (A B : Set X) (mA : MeasurableSet A)
    (D : Γ→Set X) (mD : ∀ γ, MeasurableSet (D γ))
    (hD₁ : ∀ γ, D γ⊆A) (hD₂ : ∀ γ, (fun x : X => γ • x) '' D γ⊆B)
    (hm : ∀ γ : Γ, Measurable (fun x : X => γ • x))
    (hp : ∀ γ : Γ, μ.map (fun x : X => γ • x)=μ) (K : ℕ) :
    ∃ bank : ℕ → SlotPathType (μ.restrict A) (μ.restrict B) (CountableCrossAllowed D) K,
      SlotPathBankComplete bank := by
  classical
  obtain ⟨BX,hBX,hSepX⟩ := countablySeparated_prefix_family X
  let Data := Σ k : Fin (K+1), OrbitSlotAddresses Γ k.val
  let p0 : OrbitSlotAddresses Γ 0 :=
    ⟨fun _ => 1,fun _ => 1,fun _ => 0,0,0,fun _ _ => false,fun _ _ => false,
      fun i j _ => Fin.ext (by omega),fun i j _ => Fin.ext (by omega)⟩
  let default : Data := ⟨⟨0,Nat.succ_pos K⟩,p0⟩
  let _ : Encodable Data := Encodable.ofCountable Data
  let decode (n : ℕ) : Data := (Encodable.decode (α := Data) n).getD default
  have hDec (d : Data) : decode (Encodable.encode d) = d := by
    simp [decode,Encodable.encodek]
  let b (d : Data) := makeBipartiteCrossPath μ A B mA D mD hD₁ hD₂ hm hp BX hBX K d.1.val
    (Nat.le_of_lt_succ d.1.isLt) d.2
  refine ⟨fun n => b (decode n),?_⟩
  intro k hk L R hLi hRi hF hB
  choose a ha ha' using hF
  choose c hc hc' using hB
  let u (m : ℕ) : Γ := Nat.rec 1
    (fun i prev => if hh : i < k then (c ⟨i,hh⟩)⁻¹ * a ⟨i,Nat.lt_succ_of_lt hh⟩ * prev else prev) m
  have hLu (i : Fin (k+1)) : u i.val • L 0 = L i := by
    induction i using Fin.induction with
    | zero => exact one_smul _ _
    | succ i ih =>
      have he : u i.succ.val = (c i)⁻¹ * a i.castSucc * u i.val := by
        change (if hh : i.val < k then (c ⟨i.val,hh⟩)⁻¹ * a ⟨i.val,Nat.lt_succ_of_lt hh⟩ * u i.val else u i.val) = _
        rw [dite_eq_left i.isLt]
        rfl
      change u i.val • L 0 = L i.castSucc at ih
      rw [he,mul_smul,mul_smul,ih,ha' i.castSucc,← hc' i,inv_smul_smul]
  obtain ⟨m,hBXm⟩ := finite_positions_separated_by_prefix BX hSepX L hLi
  obtain ⟨v,hBYv⟩ := finite_positions_separated_by_prefix BX hSepX R hRi
  let p : OrbitSlotAddresses Γ k := ⟨fun i => u i.val,fun i => a i * u i.val,fun _ => 0,
    m,v,fun i => prefixAddress BX m (L i),fun i => prefixAddress BX v (R i),hBXm,hBYv⟩
  let c' : Data := ⟨⟨k,Nat.lt_succ_of_le hk⟩,p⟩
  refine ⟨Encodable.encode c',?_⟩
  let W (v : SlotPathType (μ.restrict A) (μ.restrict B) (CountableCrossAllowed D) K) :=
    ∃ h : v.order = k, ∃ x ∈ v.D,
      (∀ i, v.L i x = L (Fin.cast (congrArg Nat.succ h) i)) ∧
      (∀ i, v.R i x = R (Fin.cast (congrArg Nat.succ h) i))
  change W (b (decode (Encodable.encode c')))
  rw [hDec]
  have hL' (i : Fin (k+1)) : p.a i • L 0 = L i := hLu i
  have hR' (i : Fin (k+1)) : p.b i • L 0 = R i := by
    change (a i * u i.val) • L 0 = R i
    rw [mul_smul,hLu,ha']
  refine ⟨rfl,L 0,⟨hD₁ (a 0) (ha 0),?_⟩,hL',hR'⟩
  apply mem_iInter.mpr
  intro i
  change ((p.a i • L 0 ∈ prefixAddressCell BX (p.xAddress i)) ∧
      (p.b i • L 0 ∈ prefixAddressCell BX (p.yAddress i))) ∧
    CountableCrossAllowed D (p.a i • L 0) (p.b i • L 0)
  rw [hL',hR']
  exact ⟨⟨rfl,rfl⟩,⟨a i,ha i,ha' i⟩⟩

#print axioms complete_bipartite_cross_bank
end CountablePhysicalCrossing



private theorem countable_crossing_match_at_cutoff {G X Γ : Type*}
    [Group G] [Group Γ] [Countable Γ] [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (φ : Γ →* G) (μ : Measure X)
    (hm : ∀ g : G, Measurable (fun x : X => g • x))
    (hp : ∀ g : G, μ.map (fun x : X => g • x)=μ)
    {A B : Set X} (mA : MeasurableSet A) (_mB : MeasurableSet B) (dis : Disjoint A B)
    (fA : μ A ≠ ∞) (fB : μ B ≠ ∞) {U : Set G} (eU : (1:G)∈U) (sU : ∀ g∈U,g⁻¹∈U)
    (D : Γ→Set X) (mD : ∀ γ, MeasurableSet (D γ))
    (hD₁ : ∀ γ, D γ⊆A) (hD₂ : ∀ γ, (fun x : X => φ γ • x) '' D γ⊆B)
    (hWin : ∀ γ x, x∈D γ → φ γ∈U)
    (q : Measure (X×X)) [IsFiniteMeasure q] (qx : q.fst≤μ.restrict A) (qy : q.snd≤μ.restrict B)
    (qR : ∀ᵐ z ∂q, ∃ γ, z.1∈D γ ∧ φ γ • z.1=z.2) (K : ℕ) :
    ∃ T : LocalInvolution μ U,
      (q.real univ-μ.real {x | x∈A ∧ T.run x∉A})*((K:ℝ)+1) ≤ μ.real {x | x∈A ∧ T.run x∉A} := by
  classical
  let _ : MulAction Γ X := MulAction.compHom X φ
  let μA := μ.restrict A
  let μB := μ.restrict B
  let _ : IsFiniteMeasure μA := ⟨by rw [Measure.restrict_apply_univ]; exact fA.lt_top⟩
  let _ : IsFiniteMeasure μB := ⟨by rw [Measure.restrict_apply_univ]; exact fB.lt_top⟩
  have hm' (γ : Γ) : Measurable (fun x : X => γ • x) := hm (φ γ)
  have hp' (γ : Γ) : μ.map (fun x : X => γ • x)=μ := hp (φ γ)
  have hD₂' (γ : Γ) : (fun x : X => γ • x) '' D γ⊆B := hD₂ γ
  obtain ⟨bank,hBank⟩ := complete_bipartite_cross_bank μ A B mA D mD hD₁ hD₂' hm' hp' K
  obtain ⟨γ,hγ⟩ := exists_surjective_nat Γ
  let d (i : ℕ) := D (γ i)
  let tr (i : ℕ) (x : X) := γ i • x
  have mtr (i : ℕ) : MeasurableEmbedding (tr i) := orbitTranslator_measurableEmbedding hm' (γ i)
  have hLaw (i : ℕ) : (μA.restrict (d i)).map (tr i)=μB.restrict (tr i '' d i) := by
    rw [show μA=μ.restrict A from rfl,show μB=μ.restrict B from rfl,
      Measure.restrict_restrict_of_subset (hD₁ (γ i)),
      Measure.restrict_restrict_of_subset (hD₂' (γ i))]
    exact restricted_embedding_map_eq μ μ _ (mtr i) (hp' (γ i)) _ (mD _)
  have hAllowed (x y : X) : CountableCrossAllowed D x y ↔ ∃ i,x∈d i ∧ tr i x=y := by
    constructor
    · rintro ⟨a,ha,he⟩
      obtain ⟨i,rfl⟩ := hγ a
      exact ⟨i,ha,he⟩
    · rintro ⟨i,ha,he⟩
      exact ⟨γ i,ha,he⟩
  let _ : MeasurableEq (X ⊕ Unit) := slotSumUnitMeasurableEq X
  have h0 (ν : Measure X) : slotGraph ν (fun _ : X => (Sum.inr () : X⊕Unit))=0 := by
    have e : (fun _ : X => (Sum.inr () : X⊕Unit)) ⁻¹' (Sum.inl '' (univ : Set X))=∅ := by
      ext x
      simp
    rw [slotGraph,e,Measure.restrict_empty,Measure.map_zero]
  let seed : SlotMatchState μA μB (CountableCrossAllowed D) :=
    ⟨fun _ => .inr (),fun _ => .inr (),measurable_const,measurable_const,(fun _ _ => by simp),
      (fun _ _ h => by cases h),
      (by rw [h0,Measure.map_zero]; exact Measure.zero_le _),
      (by rw [h0,Measure.map_zero]; exact Measure.zero_le _)⟩
  obtain ⟨M,_,_,_,hBest⟩ := physical_countable_slot_frontier μA μB (CountableCrossAllowed D) K
    tr d mtr (fun i => mD (γ i)) hLaw hAllowed bank hBank seed
  have leftA {x y} (h : M.left x=.inl y) : x∈A :=
    let ⟨g,hg,_⟩ := M.safe x y h; hD₁ g hg
  have rightB {x y} (h : M.left x=.inl y) : y∈B := by
    obtain ⟨g,hg,he⟩ := M.safe x y h
    exact hD₂' g ⟨x,hg,he⟩
  let read (w : (X⊕Unit)×X) : X := Sum.elim id (fun _ => w.2) w.1
  have mread : Measurable read := by
    have e : read = Sum.elim (Prod.fst : X×X→X) (Prod.snd : Unit×X→X) ∘
        (MeasurableEquiv.sumProdDistrib X Unit X) := by
      funext w
      rcases w with ⟨w,x⟩
      cases w <;> rfl
    rw [e]
    exact (measurable_fun_sum
      (f:=Sum.elim (Prod.fst : X×X→X) (Prod.snd : Unit×X→X))
      measurable_fst measurable_snd).comp (MeasurableEquiv.sumProdDistrib X Unit X).measurable
  let t (x : X) := match M.left x with
    | .inl y => y
    | .inr _ => (read (M.right x,x))
  have mT : Measurable t := by
    have e : t = fun x => read (M.left x, read (M.right x,x)) := by
      funext x
      change (match M.left x with | .inl y => y | .inr _ => read (M.right x,x)) =
        read (M.left x,read (M.right x,x))
      cases M.left x <;> rfl
    rw [e]
    exact mread.comp (M.leftM.prodMk (mread.comp (M.rightM.prodMk measurable_id)))
  have hTL {x y} (h : M.left x=.inl y) : t x=y := by simp [t,h]
  have hTR {x y} (h : M.right x=.inl y) : t x=y := by
    have hBx := rightB ((M.reciprocal y x).mpr h)
    cases e : M.left x with
    | inl z => exact (disjoint_left.1 dis (leftA e) hBx).elim
    | inr z => simp [t,e,read,h]
  have hTi : Involutive t := by
    intro x
    cases h : M.left x with
    | inl y => rw [hTL h,hTR ((M.reciprocal _ _).mp h)]
    | inr u =>
      cases e : M.right x with
      | inl y => rw [hTR e,hTL ((M.reciprocal _ _).mpr e)]
      | inr v =>
        have hx : t x=x := by simp [t,read,h,e]
        rw [hx,hx]
  have hOrb (x : X) : PhysicalOrbit (G:=Γ) x (t x) := by
    unfold PhysicalOrbit
    cases h : M.left x with
    | inl y =>
      obtain ⟨g,_,he⟩ := M.safe _ _ h
      exact ⟨g,(hTL h).trans he.symm⟩
    | inr u =>
      cases e : M.right x with
      | inl y =>
        obtain ⟨g,_,he⟩ := M.safe _ _ ((M.reciprocal _ _).mpr e)
        refine ⟨g⁻¹,?_⟩
        rw [hTR e,← he,inv_smul_smul]
      | inr v => exact ⟨1,by simp [t,read,h,e]⟩
  have hL (x : X) : ∃ g∈U,g • x=t x := by
    cases h : M.left x with
    | inl y =>
      obtain ⟨g,hD,he⟩ := M.safe _ _ h
      exact ⟨φ g,hWin g x hD,he.trans (hTL h).symm⟩
    | inr u =>
      cases e : M.right x with
      | inl y =>
        obtain ⟨g,hD,he⟩ := M.safe _ _ ((M.reciprocal _ _).mpr e)
        refine ⟨(φ g)⁻¹,sU _ (hWin g y hD),?_⟩
        change φ g • y=x at he
        rw [hTR e,← he,inv_smul_smul]
      | inr v => exact ⟨1,eU,by simp [t,read,h,e]⟩
  let T : LocalInvolution μ U := ⟨t,
    countable_orbit_borel_bijection_preserves μ hm' hp' t mT hTi.bijective hOrb,
    ae_of_all _ hTi,ae_of_all _ hL⟩
  have dEq : M.left ⁻¹' (Sum.inl '' (univ : Set X))={x | x∈A ∧ t x∉A} := by
    ext x
    constructor
    · rintro ⟨y,_,he⟩
      have eq : M.left x=.inl y := he.symm
      refine ⟨leftA eq,?_⟩
      rw [hTL eq]
      exact fun h => disjoint_left.1 dis h (rightB eq)
    · rintro ⟨hx,he⟩
      cases g : M.left x with
      | inl y => exact ⟨y,mem_univ _,g.symm⟩
      | inr u =>
        cases f : M.right x with
        | inl y => exact (disjoint_left.1 dis hx (rightB ((M.reciprocal _ _).mpr f))).elim
        | inr v => exact (he (by simpa [t,read,g,f] using hx)).elim
  have hMass : M.mass=μ.real {x | x∈A ∧ t x∉A} := by
    rw [SlotMatchState.mass,slotGraph_real_mass μA _ M.leftM,dEq]
    change (μ.restrict A).real {x | x∈A ∧ t x∉A} = _
    rw [Measure.real,Measure.restrict_eq_self μ (fun _ h => h.1)]
    rfl
  refine ⟨T,?_⟩
  have h := hBest q qR qx qy
  rwa [hMass] at h

#print axioms countable_crossing_match_at_cutoff



set_option maxHeartbeats 4200000 in
theorem counted_sector_crossing_equals_involutions {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] (mAct : Measurable (fun w : G×X => w.1 • w.2))
    (μ : Measure X) [SigmaFinite μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (hCt : ∀ᵐ x ∂μ, x∈countableOrbitSet (G:=G))
    {A : Set X} (mA : MeasurableSet A) (fA : μ A≠∞)
    {U : Set G} (oU : IsOpen U) (eU : (1:G)∈U) (sU : ∀ g∈U,g⁻¹∈U) :
    localInvolutionMass μ U A = crossingMass μ U A := by
  classical
  refine le_antisymm (local_involution_mass_le_crossing μ U mA) ?_
  refine iSup_le fun P => ?_
  have hMassL : P.law univ ≤ μ A := by
    simpa only [measure_empty,add_zero] using strip_cover_bounds_plan P.law μ μ A ∅ mA MeasurableSet.empty
      P.first P.second (P.carried.mono fun _ h => Or.inl h.1)
  let _ : IsFiniteMeasure P.law := ⟨hMassL.trans_lt fA.lt_top⟩
  have hCt' : ∀ᵐ p ∂P.law,p.1∈countableOrbitSet (G:=G) :=
    ae_of_ae_map measurable_fst.aemeasurable
      (hCt.filter_mono (Measure.absolutelyContinuous_of_le P.first).ae_le)
  have hLeftA : ∀ᵐ x ∂P.law.fst,x∈A :=
    (ae_map_iff measurable_fst.aemeasurable mA).2 (P.carried.mono fun _ h => h.1)
  have hLeftBudget : P.law.fst ≤ μ.restrict A := by
    conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hLeftA]
    exact Measure.restrict_mono_measure P.first _
  have hRight : ∀ᵐ x ∂P.law.snd,x∈Aᶜ :=
    (ae_map_iff measurable_snd.aemeasurable mA.compl).2 (P.carried.mono fun _ h => h.2.1)
  let S (n : ℕ) := Aᶜ ∩ spanningSets μ n
  have mS (n) : MeasurableSet (S n) := mA.compl.inter (measurableSet_spanningSets μ n)
  let q (n : ℕ) := P.law.restrict (Prod.snd ⁻¹' S n)
  have qF (n : ℕ) : IsFiniteMeasure (q n) := inferInstanceAs (IsFiniteMeasure (P.law.restrict _))
  have hqA (n : ℕ) : (q n).fst ≤ μ.restrict A :=
    (Measure.map_mono Measure.restrict_le_self measurable_fst).trans hLeftBudget
  have hqB (n : ℕ) : (q n).snd ≤ μ.restrict (S n) := by
    change (P.law.restrict (Prod.snd ⁻¹' S n)).map Prod.snd≤_
    rw [← Measure.restrict_map measurable_snd (mS n)]
    exact Measure.restrict_mono_measure P.second _
  have qLim : (⨆ n, q n univ)=P.law univ := by
    simp only [q,Measure.restrict_apply_univ]
    have hm : Monotone (fun n => Prod.snd ⁻¹' S n : ℕ → Set (X×X)) :=
      fun _ _ h => preimage_mono (inter_subset_inter Subset.rfl (monotone_spanningSets μ h))
    rw [← hm.measure_iUnion,← preimage_iUnion]
    have eq : (⋃ n, S n)=Aᶜ := by simp only [S,← inter_iUnion,iUnion_spanningSets,inter_univ]
    rw [eq,← Measure.map_apply measurable_snd mA.compl]
    change P.law.snd Aᶜ=P.law univ
    have h : P.law.snd Aᶜ=P.law.snd univ := measure_congr (ae_eq_univ.2 hRight)
    exact h.trans Measure.snd_univ
  rw [← qLim]
  refine iSup_le fun n => ?_
  let _ := qF n
  have sf : μ (S n) ≠ ∞ := ne_top_of_le_ne_top (measure_spanningSets_lt_top μ n).ne (measure_mono inter_subset_right)
  obtain ⟨Γ,_,_,φ,hφ⟩ := dense_countable_translator_hom (G:=G)
  let D (γ : Γ) := {x | x∈A ∧ φ γ∈U ∧ φ γ • x∈S n}
  have mD (γ) : MeasurableSet (D γ) :=
    mA.inter ((measurable_const (oU.measurableSet : MeasurableSet U)).inter ((hμ (φ γ)).measurable (mS n)))
  have hqR : ∀ᵐ z ∂q n,∃ γ, z.1∈D γ ∧ φ γ • z.1=z.2 := by
    have hAC := (Measure.absolutelyContinuous_of_le
      (show q n ≤ P.law from Measure.restrict_le_self)).ae_le
    filter_upwards [P.carried.filter_mono hAC,hCt'.filter_mono hAC,ae_restrict_mem (measurable_snd (mS n))] with z hz hc hn
    have hm' : Measurable (fun g : G => g • z.1) := mAct.comp (measurable_id.prodMk measurable_const)
    obtain ⟨γ,hg,he⟩ := (open_displacement_countable_translators φ hφ z.1 z.2 hc hm' U oU).mp hz.2.2
    exact ⟨γ,⟨hz.1,hg,he.symm ▸ hn⟩,he⟩
  let v := localInvolutionMass μ U A
  have hV : v≤μ A := by
    refine iSup_le fun T => measure_mono (fun _ h => h.1)
  have vFin : v≠∞ := ne_top_of_le_ne_top fA hV
  have qFin : q n univ ≠ ∞ := measure_ne_top _ _
  apply (ENNReal.toReal_le_toReal qFin vFin).1
  by_contra! hv
  have gap : 0 < (q n univ).toReal-v.toReal := sub_pos.mpr hv
  obtain ⟨K,hK⟩ := exists_nat_gt (v.toReal/((q n univ).toReal-v.toReal))
  obtain ⟨T,hT⟩ := countable_crossing_match_at_cutoff φ μ (fun g => (hμ g).measurable)
    (fun g => (hμ g).map_eq) mA (mS n) (disjoint_left.2 (fun _ hx hy => hy.1 hx)) fA sf eU sU D mD
    (fun _ _ h => h.1) (fun _ _ ⟨x,hx,he⟩ => he ▸ hx.2.2) (fun _ _ h => h.2.1) (q n) (hqA n) (hqB n) hqR K
  let w := μ {x | x∈A ∧ T.run x∉A}
  have hw : w≤v := le_iSup (fun Q : LocalInvolution μ U => μ {x | x∈A ∧ Q.run x∉A}) T
  have hwR : w.toReal≤v.toReal := ENNReal.toReal_mono vFin hw
  change ((q n univ).toReal-w.toReal)*((K:ℝ)+1)≤w.toReal at hT
  have he₁ := (div_lt_iff₀ gap).mp hK
  have he₂ := mul_le_mul_of_nonneg_right (sub_le_sub_left hwR (q n univ).toReal)
    (by positivity : (0:ℝ) ≤ (K:ℝ)+1)
  have e' : ((q n univ).toReal-v.toReal)*((K:ℝ)+1)≤v.toReal := he₂.trans (hT.trans hwR)
  linarith [mul_pos gap (by norm_num : (0:ℝ)<1)]

#print axioms counted_sector_crossing_equals_involutions



section PatchLocalInvolutions

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

private theorem merge_local_involutions (μ : Measure X) (U : Set G)
    {D : Set X} (mD : MeasurableSet D)
    (T : LocalInvolution (μ.restrict D) U) (S : LocalInvolution (μ.restrict Dᶜ) U)
    {A : Set X} (_mA : MeasurableSet A) :
    ∃ R : LocalInvolution μ U, μ {x | x∈A ∧ R.run x∉A} =
      (μ.restrict D) {x | x∈A ∧ T.run x∉A} +
        (μ.restrict Dᶜ) {x | x∈A ∧ S.run x∉A} := by
  classical
  let μD := μ.restrict D
  let μN := μ.restrict Dᶜ
  let r (x : X) := if x∈D then T.run x else S.run x
  have mr : Measurable r := Measurable.ite mD T.pmp.measurable S.pmp.measurable
  have hDe : r =ᵐ[μD] T.run := (ae_restrict_mem mD).mono (fun _ h => ite_eq_left h)
  have hNe : r =ᵐ[μN] S.run := (ae_restrict_mem mD.compl).mono (fun _ h => ite_eq_right h)
  have hμ : μD+μN=μ := Measure.restrict_add_restrict_compl mD
  have hp : MeasurePreserving r μ μ := ⟨mr,by
    rw [← hμ,Measure.map_add _ _ mr,Measure.map_congr hDe,Measure.map_congr hNe,T.pmp.map_eq,S.pmp.map_eq]⟩
  have hD' : ∀ᵐ x ∂μD,r (r x)=x := by
    filter_upwards [hDe,ae_transport_preserving T.pmp hDe,T.involutiveAE] with x h₁ h₂ h₃
    rw [h₁,h₂,h₃]
  have hN' : ∀ᵐ x ∂μN,r (r x)=x := by
    filter_upwards [hNe,ae_transport_preserving S.pmp hNe,S.involutiveAE] with x h₁ h₂ h₃
    rw [h₁,h₂,h₃]
  have hLoc : ∀ᵐ x ∂μ,∃ g∈U,g • x=r x := by
    rw [← hμ,ae_add_measure_iff]
    constructor
    · filter_upwards [hDe,T.localAE] with x h₁ h₂
      rwa [h₁]
    · filter_upwards [hNe,S.localAE] with x h₁ h₂
      rwa [h₁]
  let R : LocalInvolution μ U := ⟨r,hp,hμ ▸ (ae_add_measure_iff.2 ⟨hD',hN'⟩),hLoc⟩
  refine ⟨R,?_⟩
  change μ {x | x∈A ∧ r x∉A}=_
  let C := {x | x∈A ∧ r x∉A}
  have h₁ : μD C=μD {x | x∈A ∧ T.run x∉A} := by
    apply measure_congr
    filter_upwards [hDe] with x h
    simp only [C,mem_ofPred_eq,h]
  have h₂ : μN C=μN {x | x∈A ∧ S.run x∉A} := by
    apply measure_congr
    filter_upwards [hNe] with x h
    simp only [C,mem_ofPred_eq,h]
  calc
    μ C = (μD+μN) C := congrArg (fun M : Measure X => M C) hμ.symm
    _ = _ := by rw [Measure.add_apply,h₁,h₂]

end PatchLocalInvolutions

section SpatialSectorGlue
variable {G X : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]

def diffuseSector (G : Type*) {X : Type*} [Group G] [MulAction G X] : Set X :=
  (countableOrbitSet (G:=G))ᶜ

private theorem open_stabilizer_mem_countable_sector {x : X}
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    (h : IsOpen (MulAction.stabilizer G x : Set G)) :
    x∈countableOrbitSet (G:=G) := by
  have hs : Measurable (fun g : G => g • x) := mAct.comp (measurable_id.prodMk measurable_const)
  apply (countable_orbit_iff_stabilizer_nonmeagre x hs).mpr
  exact not_isMeagre_of_isOpen h ⟨1,one_smul G x⟩

theorem every_diffuse_sector_crossing_mass
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    (μ : Measure X) [SigmaFinite μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (hPair : LocalPairingOn (G:=G) μ {x | ¬ IsOpen (MulAction.stabilizer G x : Set G)})
    {A : Set X} (mA : MeasurableSet A) (hAf : μ A≠∞)
    {U : Set G} (oU : IsOpen U) (eU : (1:G)∈U) (sU : ∀ g∈U,g⁻¹∈U)
    (P : PhysicalFeasiblePlan (μ.restrict (diffuseSector G)) (μ.restrict (diffuseSector G))
      (crossingRelation U A)) :
    ∃ T : LocalInvolution (μ.restrict (diffuseSector G)) U,
      (μ.restrict (diffuseSector G)) {x | x∈A ∧ T.run x∉A}=P.law univ := by
  let N : Set X := diffuseSector G
  let ν := μ.restrict N
  have mN : MeasurableSet N := (measurableSet_countableOrbitSet mAct).compl
  have hν (g : G) : MeasurePreserving (fun x : X => g • x) ν ν := by
    refine ⟨(hμ g).measurable,?_⟩
    have he : (fun x : X => g • x) ⁻¹' N=N := by
      ext x
      exact not_congr (countableOrbitSet_invariant g x)
    change (μ.restrict N).map (fun x : X => g • x)=ν
    rw [← he,← Measure.restrict_map (hμ g).measurable mN,(hμ g).map_eq]
  have hP : LocalPairingOn (G:=G) ν N := by
    unfold LocalPairingOn at hPair ⊢
    intro D mD hD fD pD V oV eV
    have e : ν D=μ D := Measure.restrict_eq_self μ hD
    have hN (x : X) (hx : x∈D) : ¬ IsOpen (MulAction.stabilizer G x : Set G) :=
      fun h => hD hx (open_stabilizer_mem_countable_sector mAct h)
    obtain ⟨k,hk,C,mC,hC,hCD,hImage,hDis⟩ := hPair D mD hN (e ▸ fD) (e ▸ pD) V oV eV
    refine ⟨k,hk,C,mC,?_,hCD,hImage,hDis⟩
    rw [show ν C=μ C from Measure.restrict_eq_self μ (hCD.trans hD)]
    exact hC
  obtain ⟨Q,hQN,hQNull,_⟩ := printed_local_spatial_chart_sigmaFinite mAct ν hν mN hP isOpen_univ (mem_univ _)
  have hActive : ∀ᵐ x ∂ν,x∈Q.carrier := by
    apply ae_iff.mpr
    have e : ν Q.carrierᶜ=μ (N\Q.carrier) := by
      change (μ.restrict N) Q.carrierᶜ=μ (N\Q.carrier)
      rw [Measure.restrict_apply Q.measurableCarrier.compl,sdiff_eq,inter_comm]
    change ν Q.carrierᶜ=0
    rw [e]
    exact (Measure.restrict_eq_self μ sdiff_subset).symm.trans hQNull
  exact every_crossing_mass_realized_on_diffuse_chart mAct ν Q hActive mA
    (ne_top_of_le_ne_top hAf (Measure.restrict_le_self A)) oU eU sU P

#print axioms every_diffuse_sector_crossing_mass
end SpatialSectorGlue



section FullSpatialLocalCrossing
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

private noncomputable def restrict_crossing_to_invariant_sector
    {μ : Measure X} {U : Set G} {A : Set X}
    (P : PhysicalFeasiblePlan μ μ (crossingRelation U A))
    {D : Set X} (mD : MeasurableSet D) (hD : ∀ (g : G) (x : X), g • x∈D ↔ x∈D) :
    PhysicalFeasiblePlan (μ.restrict D) (μ.restrict D) (crossingRelation U A) := by
  let q := P.law.restrict (Prod.fst ⁻¹' D)
  have e : (Prod.fst ⁻¹' D : Set (X×X)) =ᵐ[P.law] Prod.snd ⁻¹' D := by
    filter_upwards [P.carried] with z hz
    obtain ⟨g,_,he⟩ := hz.2.2
    apply propext
    change z.1∈D ↔ z.2∈D
    rw [← he,hD]
  refine ⟨q,?_,?_,P.carried.filter_mono (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le⟩
  · change (P.law.restrict (Prod.fst ⁻¹' D)).map Prod.fst ≤ _
    rw [← Measure.restrict_map measurable_fst mD]
    exact Measure.restrict_mono_measure P.first _
  · change (P.law.restrict (Prod.fst ⁻¹' D)).map Prod.snd ≤ _
    rw [Measure.restrict_congr_set e,← Measure.restrict_map measurable_snd mD]
    exact Measure.restrict_mono_measure P.second _

variable [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G] [StandardBorelSpace X]

set_option maxHeartbeats 3300000 in
theorem full_spatial_crossing_equals_involutions_with_pairing
    (mAct : Measurable (fun w : G×X => w.1 • w.2)) (μ : Measure X) [SigmaFinite μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (hPair : LocalPairingOn (G:=G) μ {x | ¬ IsOpen (MulAction.stabilizer G x : Set G)})
    {A : Set X} (mA : MeasurableSet A) (hAf : μ A≠∞)
    {U : Set G} (oU : IsOpen U) (eU : (1:G)∈U) (sU : ∀ g∈U,g⁻¹∈U) :
    localInvolutionMass μ U A=crossingMass μ U A := by
  refine le_antisymm (local_involution_mass_le_crossing μ U mA) ?_
  refine iSup_le fun P => ?_
  let D : Set X := countableOrbitSet (G:=G)
  let N : Set X := Dᶜ
  let μD := μ.restrict D
  let μN := μ.restrict N
  have mD : MeasurableSet D := measurableSet_countableOrbitSet mAct
  have iD : ∀ (g : G) (x : X), g • x∈D ↔ x∈D := countableOrbitSet_invariant
  have iN : ∀ (g : G) (x : X), g • x∈N ↔ x∈N := fun g x => not_congr (iD g x)
  have aeD : ∀ᵐ x ∂μD,x∈D := ae_restrict_mem mD
  have hμD (g : G) : MeasurePreserving (fun x : X => g • x) μD μD := by
    refine ⟨(hμ g).measurable,?_⟩
    have he : (fun x : X => g • x) ⁻¹' D=D := ext fun x => iD g x
    change (μ.restrict D).map (fun x : X => g • x)=μD
    rw [← he,← Measure.restrict_map (hμ g).measurable mD,(hμ g).map_eq]
  let P_D := restrict_crossing_to_invariant_sector P mD iD
  let P_N := restrict_crossing_to_invariant_sector P mD.compl iN
  have hMass : P_D.law univ+P_N.law univ=P.law univ := by
    change (P.law.restrict (Prod.fst ⁻¹' D)) univ+
      (P.law.restrict (Prod.fst ⁻¹' Dᶜ)) univ = _
    have e : (Prod.fst ⁻¹' Dᶜ : Set (X×X)) = (Prod.fst ⁻¹' D)ᶜ := rfl
    rw [← Measure.add_apply,e,Measure.restrict_add_restrict_compl (measurable_fst mD)]
  obtain ⟨T_N,hN⟩ := every_diffuse_sector_crossing_mass mAct μ hμ hPair mA hAf oU eU sU P_N
  have eCt := counted_sector_crossing_equals_involutions mAct μD hμD aeD mA
    (ne_top_of_le_ne_top hAf (Measure.restrict_le_self A)) oU eU sU
  rw [← hMass]
  have hB : P_D.law univ ≤ localInvolutionMass μD U A := eCt.symm ▸
    le_iSup (fun P : PhysicalFeasiblePlan μD μD (crossingRelation U A) => P.law univ) P_D
  apply (add_le_add hB (le_refl _)).trans
  let _ : Nonempty (LocalInvolution μD U) := ⟨⟨id,MeasurePreserving.id _,ae_of_all _ (fun _ => rfl),
    ae_of_all _ (fun x => ⟨1,eU,one_smul G x⟩)⟩⟩
  rw [localInvolutionMass,ENNReal.iSup_add]
  refine iSup_le fun T_D => ?_
  let T_N' : LocalInvolution (μ.restrict Dᶜ) U := T_N
  obtain ⟨T,hT⟩ := merge_local_involutions μ U mD T_D T_N' mA
  rw [← hN]
  change (μ.restrict D) {x | x∈A ∧ T_D.run x∉A} +
    (μ.restrict Dᶜ) {x | x∈A ∧ T_N'.run x∉A} ≤ _
  rw [← hT]
  exact le_iSup (fun R : LocalInvolution μ U => μ {x | x∈A ∧ R.run x∉A}) T

/-- Proposition 14.6.4: exact equivalent conditions, pointwise
attaining strip prices, equality of actual crossing capacities
when the pairing holds, and exact (not just approximate) replay
of every feasible diffuse crossing mass. -/
theorem printed_crossing_mass_finite_neighborhoods
    (mAct : Measurable (fun w : G×X => w.1 • w.2)) (μ : Measure X) [SigmaFinite μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ) :
    (HasVanishingInvolutionCrossing (G:=G) μ ↔ HasVanishingLocalCrossing (G:=G) μ) ∧
    (HasVanishingLocalCrossing (G:=G) μ ↔ HasFiniteExpansionPatches (G:=G) μ) ∧
    (∀ (A : Set X), MeasurableSet A → μ A≠∞ → ∀ (U : Set G), IsOpen U →
      ∃ L R : Set X, MeasurableSet L ∧ MeasurableSet R ∧ L⊆A ∧
        (∀ z ∈ crossingRelation U A, z.1 ∈ L ∨ z.2 ∈ R) ∧ μ L+μ R=crossingMass μ U A) ∧
    (LocalPairingOn (G:=G) μ {x | ¬ IsOpen (MulAction.stabilizer G x : Set G)} →
      ∀ (A : Set X), MeasurableSet A → μ A≠∞ →
      ∀ (U : Set G), IsOpen U → (1:G)∈U → (∀ g∈U,g⁻¹∈U) →
      localInvolutionMass μ U A=crossingMass μ U A ∧
      ∀ (P : PhysicalFeasiblePlan (μ.restrict (diffuseSector G)) (μ.restrict (diffuseSector G))
          (crossingRelation U A)),
        ∃ T : LocalInvolution (μ.restrict (diffuseSector G)) U,
          (μ.restrict (diffuseSector G)) {x | x∈A ∧ T.run x∉A}=P.law univ) := by
  refine ⟨?_,(finite_patches_iff_localized_crossing_vanishes mAct μ).symm,?_,?_⟩
  · constructor
    · intro h A mA hAf ε ep
      obtain ⟨U,oU,eU,sU,hU⟩ := h A mA hAf ε ep
      have hEq := full_spatial_crossing_equals_involutions_with_pairing mAct μ hμ
        (vanishing_involution_crossing_forces_pairing mAct μ hμ h) mA hAf oU eU sU
      exact ⟨U,oU,eU,sU,hEq ▸ hU⟩
    · intro h A mA fA ε ep
      obtain ⟨U,oU,eU,sU,hU⟩ := h A mA fA ε ep
      exact ⟨U,oU,eU,sU,(local_involution_mass_le_crossing μ U mA).trans hU⟩
  · intro A mA fA U oU
    let _ := upgradeStandardBorel X
    exact local_crossing_minimum_strips mAct μ oU.measurableSet mA fA
  · intro hp A mA fA U oU eU sU
    exact ⟨full_spatial_crossing_equals_involutions_with_pairing mAct μ hμ hp mA fA oU eU sU,
      every_diffuse_sector_crossing_mass mAct μ hμ hp mA fA oU eU sU⟩

#print axioms printed_crossing_mass_finite_neighborhoods
end FullSpatialLocalCrossing



/-- The exact closed formulas in the printed statement use the
usual modulo-null symmetric difference and an infimum over identity
windows. The previous formulations merely expose their witnesses. -/
structure SymmetricIdentityWindow (G : Type*) [Group G] [TopologicalSpace G] where
  set : Set G
  isOpen : IsOpen set
  identity : (1:G)∈set
  inverse : ∀ g∈set,g⁻¹∈set

theorem window_iInf_zero_iff {I : Type*} (f : I→ℝ≥0∞) :
    (⨅ i,f i)=0 ↔ ∀ ε : ℝ, 0<ε → ∃ i,f i≤ENNReal.ofReal ε := by
  constructor
  · intro h ε hε
    obtain ⟨i,hi⟩ := iInf_lt_iff.1 (h.symm ▸ ENNReal.ofReal_pos.mpr hε)
    exact ⟨i,hi.le⟩
  · intro h
    by_contra hz
    let v := ⨅ i,f i
    have hv : 0<v := bot_lt_iff_ne_bot.mpr hz
    by_cases ht : v=∞
    · obtain ⟨i,hi⟩ := h 1 one_pos
      have hF := (iInf_le f i).trans hi
      change v≤_ at hF
      rw [ht,ENNReal.ofReal_one] at hF
      exact (not_le_of_gt ENNReal.one_lt_top) hF
    · let ε := v.toReal/2
      have hp := ENNReal.toReal_pos hz ht
      obtain ⟨i,hi⟩ := h ε (half_pos hp)
      have hlt : ENNReal.ofReal ε < v := by
        calc
          _ < ENNReal.ofReal v.toReal := (ENNReal.ofReal_lt_ofReal_iff hp).2 (by dsimp [ε]; linarith)
          _ = v := ENNReal.ofReal_toReal ht
      exact (not_le_of_gt hlt) ((iInf_le f i).trans hi)

theorem localInvolutionMass_half_supremum {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] (μ : Measure X) (U : Set G) {A : Set X} (mA : MeasurableSet A) :
    localInvolutionMass μ U A =
      (2:ℝ≥0∞)⁻¹ * (⨆ T : LocalInvolution μ U, μ ((T.run ⁻¹' A) ∆ A)) := by
  unfold localInvolutionMass
  simp_rw [involution_score_half_symmDiff μ _ mA]
  rw [ENNReal.mul_iSup]

theorem printed_condition_one_as_infimum {G X : Type*}
    [Group G] [TopologicalSpace G] [MulAction G X] [MeasurableSpace X] (μ : Measure X) :
    HasVanishingInvolutionCrossing (G:=G) μ ↔
      ∀ A : Set X, MeasurableSet A → μ A≠∞ →
        (⨅ U : SymmetricIdentityWindow G, (2:ℝ≥0∞)⁻¹*
          (⨆ T : LocalInvolution μ U.set, μ ((T.run ⁻¹' A) ∆ A)))=0 := by
  constructor
  · intro h A mA fA
    simp_rw [← localInvolutionMass_half_supremum μ _ mA]
    refine (window_iInf_zero_iff _).2 fun ε ep => ?_
    obtain ⟨U,oU,eU,sU,hU⟩ := h A mA fA ε ep
    exact ⟨⟨U,oU,eU,sU⟩,hU⟩
  · intro h A mA fA ε ep
    have hz := h A mA fA
    simp_rw [← localInvolutionMass_half_supremum μ _ mA] at hz
    obtain ⟨U,hU⟩ := (window_iInf_zero_iff _).1 hz ε ep
    exact ⟨U.set,U.isOpen,U.identity,U.inverse,hU⟩

theorem printed_condition_two_as_infimum {G X : Type*}
    [Group G] [TopologicalSpace G] [MulAction G X] [MeasurableSpace X] (μ : Measure X) :
    HasVanishingLocalCrossing (G:=G) μ ↔
      ∀ A : Set X, MeasurableSet A → μ A≠∞ →
        (⨅ U : SymmetricIdentityWindow G, crossingMass μ U.set A)=0 := by
  constructor
  · intro h A mA fA
    refine (window_iInf_zero_iff _).2 fun ε ep => ?_
    obtain ⟨U,oU,eU,sU,hU⟩ := h A mA fA ε ep
    exact ⟨⟨U,oU,eU,sU⟩,hU⟩
  · intro h A mA fA ε ep
    obtain ⟨U,hU⟩ := (window_iInf_zero_iff _).1 (h A mA fA) ε ep
    exact ⟨U.set,U.isOpen,U.identity,U.inverse,hU⟩

#print axioms printed_condition_one_as_infimum
#print axioms printed_condition_two_as_infimum

end InvariantsUniversality.Transport.LocalCrossing

