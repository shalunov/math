module

public import RecoverableLabels
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace InvariantsAndUniversality.MeasureGeometry

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option maxHeartbeats 900000

/-- Existing book convention: all proper affine splits, after clearing the
mixture weights. This is indexed only by the actual fixed-marginal family. -/
def IdealAffineExtreme (P : Y → Measure S) (y : Y) : Prop :=
  ∀ u v : Y, ∀ a b : ℝ≥0∞, a ≠ 0 → b ≠ 0 → a+b = 1 →
    a • P u + b • P v = P y → P u = P y ∧ P v = P y

def IdealEventTrace (p : S → X) (η : Measure S) : Prop :=
  ∀ C : Set S, MeasurableSet C → ∃ E : Set X, MeasurableSet E ∧ C =ᵐ[η] p ⁻¹' E

private theorem submarginal_liftRN {p : S → X} (hp : Measurable p)
    (v : Measure S) [IsFiniteMeasure v] (γ : Measure X) (hγ : γ ≤ v.map p) :
    ∃ a, a ≤ v ∧ a.map p = γ := by
  let : IsFiniteMeasure γ := isFiniteMeasure_of_le _ hγ
  refine ⟨baseDensityRow p (v.map p) v γ,?_,baseDensityRow_map hp rfl hγ.absolutelyContinuous⟩
  have h := baseDensityRow_mono hp (show v.map p = v.map p from rfl) hγ
  rw [baseDensityRow_base_self hp rfl] at h
  exact h

private theorem ideal_trace_of_disjoint_marginals {p : S → X} (hp : Measurable p)
    (ρ : Measure S) {C : Set S}
    (h : Disjoint ((ρ.restrict C).map p) ((ρ.restrict Cᶜ).map p)) :
    ∃ D : Set X, MeasurableSet D ∧ C =ᵐ[ρ] p ⁻¹' D := by
  obtain ⟨B,hB,hleft,hright⟩ := Measure.mutuallySingular_iff_disjoint.mpr h
  refine ⟨Bᶜ,hB.compl,ae_eq_set.mpr ⟨?_,?_⟩⟩
  · simpa only [Measure.map_apply hp hB,Measure.restrict_apply (hp hB),
      sdiff_eq,preimage_compl,compl_compl,inter_comm] using hleft
  · simpa only [Measure.map_apply hp hB.compl,Measure.restrict_apply (hp hB.compl),
      sdiff_eq] using hright

theorem idealExtreme_iff_trace
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ) (y : Y) :
    IdealAffineExtreme P y ↔ IdealEventTrace p (P y) := by
  constructor
  · intro h C hC
    let l := (P y).restrict C
    let r := (P y).restrict Cᶜ
    let γ := l.map p ⊓ r.map p
    by_cases hg : γ = 0
    · exact ideal_trace_of_disjoint_marginals hp (P y) (disjoint_iff.mpr hg)
    obtain ⟨a,ha,ham⟩ := submarginal_liftRN hp l γ inf_le_left
    obtain ⟨b,hb,hbm⟩ := submarginal_liftRN hp r γ inf_le_right
    have hab : a+b ≤ P y := (add_le_add ha hb).trans_eq (Measure.restrict_add_restrict_compl hC)
    let : IsFiniteMeasure (a+b) := isFiniteMeasure_of_le _ hab
    let d := P y - (a+b)
    have he : d+a+b = P y := by
      rw [add_assoc]
      exact Measure.sub_add_cancel_of_le hab
    let u := d+a+a
    let v := d+b+b
    have hum : u.map p = μ := by
      rw [← hP y,← he]
      simp only [u,Measure.map_add _ _ hp,ham,hbm]
    have hvm : v.map p = μ := by
      rw [← hP y,← he]
      simp only [v,Measure.map_add _ _ hp,ham,hbm]
    have ha' := (CountablyGeneratedAC.generator P y).mono (ha.trans Measure.restrict_le_self)
    have hb' := (CountablyGeneratedAC.generator P y).mono (hb.trans Measure.restrict_le_self)
    have hd' : CountablyGeneratedAC P d := (CountablyGeneratedAC.generator P y).mono Measure.sub_le
    let : IsFiniteMeasure u := measure_solidHull_finite hp hum.le
    let : IsFiniteMeasure v := measure_solidHull_finite hp hvm.le
    obtain ⟨i,hi⟩ := hFull u ((hd'.add ha').add ha') hum
    obtain ⟨j,hj⟩ := hFull v ((hd'.add hb').add hb') hvm
    have hs : u+v=P y+P y := by
      rw [← he]
      dsimp [u,v]
      ac_rfl
    have hhalf : (1/2 : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨one_ne_zero,ENNReal.ofNat_ne_top⟩
    have hmix : (1/2 : ℝ≥0∞) • P i + (1/2 : ℝ≥0∞) • P j = P y := by
      rw [hi,hj,← smul_add,hs,smul_add,← add_smul,ENNReal.add_halves,one_smul]
    have hu : u = P y := by
      rw [← hi]
      exact (h i j (1/2) (1/2) hhalf hhalf (ENNReal.add_halves _) hmix).1
    have hbn : b C = 0 := hb.absolutelyContinuous
      (by dsimp [r]; rw [Measure.restrict_apply hC,inter_compl_self,measure_empty])
    have han : a Cᶜ = 0 := ha.absolutelyContinuous
      (by dsimp [l]; rw [Measure.restrict_apply hC.compl,compl_inter_self,measure_empty])
    have heval := congrArg (fun w : Measure S => w C) (hu.trans he.symm)
    simp only [u,Measure.add_apply,hbn,add_zero] at heval
    have hfin (i : Measure S) (hle : i ≤ P y) : i C ≠ ∞ :=
      ne_top_of_le_ne_top (measure_ne_top _ _) (hle C)
    have hd_fin := hfin d Measure.sub_le
    have ha_fin := hfin a (ha.trans Measure.restrict_le_self)
    have h0 : a C = 0 := by
      have h1 : a C + a C = a C := (ENNReal.add_right_inj hd_fin).mp
        (by simpa only [add_assoc] using heval)
      exact (ENNReal.add_right_inj ha_fin).mp (h1.trans (add_zero _).symm)
    have ham0 : a univ = 0 := by
      rw [← union_compl_self C,measure_union disjoint_compl_right hC.compl,h0,han,zero_add]
    exfalso
    apply hg
    rw [← ham,Measure.measure_univ_eq_zero.mp ham0,Measure.map_zero]
  · intro h u v a b ha hb _ hab
    have hh (i : Y) (c : ℝ≥0∞) (hc : c ≠ 0) (hle : c • P i ≤ P y) : P i = P y := by
      have hac : P i ≪ P y := by
        intro E hE
        have hl := hle E
        rw [Measure.smul_apply,smul_eq_mul,hE] at hl
        exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hl)).resolve_left hc
      ext E hE
      obtain ⟨B,hB,hEB⟩ := h E hE
      calc
        P i E = P i (p ⁻¹' B) := measure_congr (hac.ae_le hEB)
        _ = (P i).map p B := (Measure.map_apply hp hB).symm
        _ = (P y).map p B := by rw [hP i,hP y]
        _ = P y (p ⁻¹' B) := Measure.map_apply hp hB
        _ = P y E := (measure_congr hEB).symm
    exact ⟨hh u a ha (hab ▸ le_add_of_nonneg_right (bot_le : (0 : Measure S) ≤ b • P v)),
      hh v b hb (hab ▸ le_add_of_nonneg_left (bot_le : (0 : Measure S) ≤ a • P u))⟩

/-- Every one of m disjoint available rows needs a distinct extreme trace
on any positive common base patch.  The cover may have arbitrary weights:
absolute continuity with respect to the (unweighted) sum is sufficient. -/
theorem traceCover_card
    {p : S → X} (hp : Measurable p) (μ : Measure X) {B : Set X}
    (hB : MeasurableSet B) (hBp : 0 < μ B)
    {m N : ℕ} (C : Fin m → Set S) (hC : ∀ j, MeasurableSet (C j))
    (hd : Pairwise (Function.onFun Disjoint C)) (u : Fin m → Measure S)
    (hu : ∀ j, (u j).map p = μ.restrict B ∧ u j (C j)ᶜ = 0)
    (v : Fin N → Measure S) (hv : ∀ i, (v i).map p = μ)
    (ht : ∀ i, IdealEventTrace p (v i)) (hac : ∀ j, u j ≪ Measure.sum v) :
    m ≤ N := by
  classical
  choose E hE hTr using (fun i j => ht i (C j) (hC j))
  have hdis (i : Fin N) {j k : Fin m} (hjk : j ≠ k) : μ (E i j ∩ E i k) = 0 := by
    have hz : (p ⁻¹' (E i j ∩ E i k)) =ᵐ[v i] (∅ : Set S) := by
      filter_upwards [hTr i j,hTr i k] with x h1 h2
      apply propext
      constructor
      · intro hx
        exact disjoint_left.mp (hd hjk) ((Iff.of_eq h1).mpr hx.1) ((Iff.of_eq h2).mpr hx.2)
      · exact False.elim
    rw [← hv i,Measure.map_apply hp ((hE i j).inter (hE i k)),measure_congr hz,measure_empty]
  have hcov (j : Fin m) : μ (B \ ⋃ i, E i j) = 0 := by
    let D := B \ ⋃ i, E i j
    have hD : MeasurableSet D := hB.diff (MeasurableSet.iUnion (fun i => hE i j))
    have hzero₁ (i : Fin N) : (v i) ((p ⁻¹' D) ∩ C j) = 0 := by
      have he : ((p ⁻¹' D) ∩ C j) =ᵐ[v i] (∅ : Set S) := by
        filter_upwards [hTr i j] with x hx
        apply propext
        constructor
        · intro h
          exact h.1.2 (mem_iUnion.mpr ⟨i,(Iff.of_eq hx).mp h.2⟩)
        · exact False.elim
      rw [measure_congr he,measure_empty]
    have hzero : u j ((p ⁻¹' D) ∩ C j) = 0 := by
      apply hac j
      rw [Measure.sum_apply _ ((hp hD).inter (hC j))]
      exact ENNReal.tsum_eq_zero.mpr hzero₁
    have hsub : p ⁻¹' D ⊆ ((p ⁻¹' D) ∩ C j) ∪ (C j)ᶜ := by
      intro x hx
      by_cases h : x ∈ C j
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr h
    have h0 := measure_mono_null hsub (measure_union_null hzero (hu j).2)
    rw [← Measure.map_apply hp hD,(hu j).1,Measure.restrict_apply hD,
      inter_eq_left.mpr (show D ⊆ B from sdiff_subset)] at h0
    exact h0
  let Dbad := (⋃ j, B \ ⋃ i, E i j) ∪
    ⋃ i, ⋃ t : {jk : Fin m × Fin m // jk.1 ≠ jk.2}, E i t.1.1 ∩ E i t.1.2
  have hDbad : μ Dbad = 0 := measure_union_null (measure_iUnion_null hcov)
    (measure_iUnion_null (fun i => measure_iUnion_null (fun t => hdis i t.2)))
  have hex : ∃ x ∈ B, x ∉ Dbad := by
    by_contra hn
    have hBD : B ⊆ Dbad := by
      intro x hx
      by_contra hd
      exact hn ⟨x,hx,hd⟩
    exact hBp.ne' (measure_mono_null hBD hDbad)
  obtain ⟨x,hx,hxbad⟩ := hex
  have hi (j : Fin m) : ∃ i : Fin N, x ∈ E i j := by
    by_contra hn
    exact hxbad (Or.inl (mem_iUnion.mpr ⟨j,hx,fun h => hn (mem_iUnion.mp h)⟩))
  choose f hf using hi
  have hinj : Function.Injective f := by
    intro j k he
    by_contra hn
    exact hxbad (Or.inr (mem_iUnion.mpr ⟨f j,mem_iUnion.mpr
      ⟨⟨(j,k),hn⟩,hf j,he.symm ▸ hf k⟩⟩))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hinj

theorem commonController_forLabelRows
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {A : ℕ → Set X} (z : DisjointLabelRows P p μ A) :
    ∃ y, ∀ j, z.row j ≪ P y := by
  obtain ⟨w,hw,hws⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable
    (ε := 1) (by simp) (fun _ : ℕ => (1 : ℝ≥0∞)) (by simp)
  simp only [one_mul] at hws
  let q (j : ℕ) := (w j : ℝ≥0∞) • z.row j
  let a := Measure.sum q
  have hle : a.map p ≤ μ := by
    rw [show a = Measure.sum q from rfl,Measure.map_sum hp.aemeasurable]
    apply Measure.le_iff.mpr
    intro E hE
    rw [Measure.sum_apply _ hE]
    calc
      _ ≤ ∑' j, (w j : ℝ≥0∞) * μ E := by
        apply ENNReal.tsum_le_tsum
        intro j
        rw [show q j = (w j : ℝ≥0∞) • z.row j from rfl, Measure.map_smul _ hp.aemeasurable,
          (z.supported j).1.2,Measure.smul_apply,smul_eq_mul]
        gcongr
        exact Measure.restrict_le_self
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_right]
        calc
          _ ≤ 1 * μ E := by gcongr
          _ = _ := one_mul _
  have ha : CountablyGeneratedAC P a :=
    CountablyGeneratedAC.sum (fun j => (z.supported j).1.1.smul _)
  let y₀ : Y := Classical.choice ‹Nonempty Y›
  let : IsFiniteMeasure (a.map p) := isFiniteMeasure_of_le _ hle
  let γ := μ - a.map p
  let : IsFiniteMeasure γ := isFiniteMeasure_of_le _ Measure.sub_le
  let d := baseDensityRow p μ (P y₀) γ
  have hdm : d.map p = γ := baseDensityRow_map hp (hP y₀) Measure.sub_le.absolutelyContinuous
  have hdb := (CountablyGeneratedAC.generator P y₀).trans_ac (baseDensityRow_AC p μ (P y₀) γ)
  have hmap : (a+d).map p = μ := by
    rw [Measure.map_add _ _ hp,hdm,add_comm]
    exact Measure.sub_add_cancel_of_le hle
  let : IsFiniteMeasure (a+d) := measure_solidHull_finite hp hmap.le
  obtain ⟨y,hy⟩ := hFull (a+d) (ha.add hdb) hmap
  refine ⟨y,fun j => ?_⟩
  have hq : q j ≤ P y := by
    rw [hy]
    exact (Measure.le_sum q j).trans (le_add_of_nonneg_right (bot_le : (0 : Measure S) ≤ d))
  intro E hE
  have hh := hq E
  rw [hE] at hh
  change (w j : ℝ≥0∞) * z.row j E ≤ 0 at hh
  exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hh)).resolve_left (by exact_mod_cast (hw j).ne')


private theorem rankOne_conull (P : Y → Measure S) [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X)
    (hP : ∀ y, (P y).map p = μ) {R : Set X}
    (hR : ObservationRankLevel P p μ {C | MeasurableSet C} 1 R) :
    μ Rᶜ = 0 := by
  by_contra hn
  let y : Y := Classical.choice ‹Nonempty Y›
  let ρ := (P y).restrict (p ⁻¹' Rᶜ)
  have hρ : ρ.map p = μ.restrict Rᶜ := by
    rw [show ρ = (P y).restrict (p ⁻¹' Rᶜ) from rfl,← Measure.restrict_map hp hR.1.compl,hP]
  have hObs : RankObservedOn P p μ {C | MeasurableSet C} Rᶜ 1 := by
    refine ⟨Rᶜ,Subset.rfl,hR.1.compl,bot_lt_iff_ne_bot.mpr hn,fun _ => univ,
      fun _ => MeasurableSet.univ,?_,fun _ => ⟨ρ,⟨?_,hρ⟩,?_⟩⟩
    · intro i j hne
      exact (hne (Subsingleton.elim i j)).elim
    · exact (CountablyGeneratedAC.generator P y).mono Measure.restrict_le_self
    · simp
  have hh := (hR.2 Rᶜ hR.1.compl).mpr hObs
  rw [compl_inter_self,measure_empty] at hh
  exact (lt_irrefl _ hh)

private theorem ideal_trace_base_paste {p : S → X} (_hp : Measurable p)
    {u v : Measure S} (hu : IdealEventTrace p u) (hv : IdealEventTrace p v)
    {E : Set X} (hE : MeasurableSet E)
    (hs : u (p ⁻¹' E)ᶜ = 0) (ht : v (p ⁻¹' E) = 0) :
    IdealEventTrace p (u+v) := by
  intro C hC
  obtain ⟨A,hA,hCA⟩ := hu C hC
  obtain ⟨B,hB,hCB⟩ := hv C hC
  refine ⟨(E ∩ A) ∪ (Eᶜ ∩ B),(hE.inter hA).union (hE.compl.inter hB),?_⟩
  have hCa : C =ᵐ[u] p ⁻¹' ((E ∩ A) ∪ (Eᶜ ∩ B)) := by
    have he : ∀ᵐ s ∂u, p s ∈ E := ae_iff.mpr (show u {s | ¬p s ∈ E} = 0 from hs)
    filter_upwards [hCA,he] with s h1 h2
    simpa only [mem_preimage,mem_union,mem_inter_iff,mem_compl_iff,h2,true_and,
      not_true_eq_false,false_and,or_false] using h1
  have hCb : C =ᵐ[v] p ⁻¹' ((E ∩ A) ∪ (Eᶜ ∩ B)) := by
    have he : ∀ᵐ s ∂v, p s ∉ E := by
      apply ae_iff.mpr
      rw [show {s | ¬ ¬ p s ∈ E} = p ⁻¹' E by ext; simp]
      exact ht
    filter_upwards [hCB,he] with s h1 h2
    simpa only [mem_preimage,mem_union,mem_inter_iff,mem_compl_iff,h2,not_false_eq_true,true_and,
      false_and,false_or] using h1
  exact (ae_add_measure_iff.mpr ⟨hCa,hCb⟩)

theorem boundedRank_extremeDominators
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ → Set X} (hR : ∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (N : ℕ) (hN : μ (R (N+1)) = 0) :
    ∃ e : Fin N → Y, (∀ i, IdealAffineExtreme P (e i)) ∧
      ∀ y, P y ≤ Measure.sum (fun i => P (e i)) := by
  classical
  obtain ⟨Q,hQanti,hQ,⟨z⟩⟩ := finiteSimplex_positive P hp μ hP hFull
  let L := ⋃ n, Q n \ Q (n+1)
  let U := ⋂ n, Q n
  let A (j : ℕ) := L ∩ Q (j+1)
  have hL : MeasurableSet L := MeasurableSet.iUnion (fun n => (hQ n).1.diff (hQ (n+1)).1)
  have hA (j) : MeasurableSet (A j) := hL.inter (hQ (j+1)).1
  have hQN : μ (Q (N+1)) = 0 := by
    by_contra hn
    have h := ((hQ (N+1)).2 univ MeasurableSet.univ).mp (by
      rw [univ_inter]
      exact bot_lt_iff_ne_bot.mpr hn)
    have hh := ((hR (N+1)).2 univ MeasurableSet.univ).mpr h
    rw [univ_inter,hN] at hh
    exact (lt_irrefl _ hh)
  have hU : μ U = 0 := measure_mono_null (iInter_subset Q (N+1)) hQN
  have hQ1 : μ (Q 1)ᶜ = 0 := rankOne_conull P hp μ hP (hQ 1)
  have hcover : A 0 ∪ U = Q 1 := rankLevel_finite_or_infinite hQanti 1
  have hA0 : μ (A 0)ᶜ = 0 := by
    have hs : (A 0)ᶜ ⊆ (Q 1)ᶜ ∪ U := by
      intro x hx
      by_cases h : x ∈ Q 1
      · have h' : x ∈ A 0 ∪ U := by rwa [hcover]
        exact Or.inr (h'.resolve_left hx)
      · exact Or.inl h
    exact measure_mono_null hs (measure_union_null hQ1 hU)
  have hL0 : μ Lᶜ = 0 := measure_mono_null (compl_subset_compl.mpr inter_subset_left) hA0
  have hzeroRow (j : ℕ) (hj : N ≤ j) : (z.row j) = 0 := by
    have hz : μ (A j) = 0 := measure_mono_null (inter_subset_right.trans
      (hQanti (Nat.succ_le_succ hj))) hQN
    apply Measure.measure_univ_eq_zero.mp
    rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,z.marginal,
      Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact hz
  have hFirst : (z.row 0).map p = μ := by
    rw [z.marginal]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hA0)
  let rest (j : ℕ) := (z.row 0).restrict (p ⁻¹' (A j)ᶜ)
  let w (j : ℕ) := z.row j + rest j
  have hwm (j) : (w j).map p = μ := by
    rw [show w j = z.row j + rest j from rfl,Measure.map_add _ _ hp,z.marginal,
      show rest j = (z.row 0).restrict (p ⁻¹' (A j)ᶜ) from rfl,← Measure.restrict_map hp (hA j).compl,
      hFirst,Measure.restrict_add_restrict_compl (hA j)]
  have hwB (j) : CountablyGeneratedAC P (w j) :=
    (z.generated j).add ((z.generated 0).mono Measure.restrict_le_self)
  have hE (j) : IdealEventTrace p (w j) := by
    have hrest : IdealEventTrace p (rest j) := by
      intro C hC
      obtain ⟨B,hB,hCB⟩ := z.trace 0 C hC
      exact ⟨B,hB,Measure.restrict_le_self.absolutelyContinuous.ae_le hCB⟩
    refine ideal_trace_base_paste hp (z.trace j) hrest (hA j) ?_ ?_
    · rw [← preimage_compl,← Measure.map_apply hp (hA j).compl,z.marginal,
        Measure.restrict_apply (hA j).compl,compl_inter_self,measure_empty]
    · rw [show rest j = (z.row 0).restrict (p ⁻¹' (A j)ᶜ) from rfl,
        Measure.restrict_apply (hp (hA j)),← preimage_inter,inter_compl_self,preimage_empty,measure_empty]
  have hex (j) : ∃ y, P y = w j := by
    let : IsFiniteMeasure (w j) := measure_solidHull_finite hp (hwm j).le
    exact hFull (w j) (hwB j) (hwm j)
  choose e he using hex
  refine ⟨fun i => e i.val,fun i => (idealExtreme_iff_trace P hp μ hP hFull _).mpr
    (by rw [he i.val]; exact hE i.val),fun y => ?_⟩
  have hf : (P y).restrict (p ⁻¹' L) = P y := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply ae_iff.mpr
    change (P y) (p ⁻¹' Lᶜ) = 0
    rw [← Measure.map_apply hp hL.compl,hP]
    exact hL0
  calc
    P y = Measure.sum (fun j => (P y).restrict (z.carrier j)) := hf.symm.trans
      (z.decompose (P y) (CountablyGeneratedAC.generator P y))
    _ ≤ Measure.sum z.row := by
      intro E
      simp only [Measure.sum_apply_of_countable]
      exact ENNReal.tsum_le_tsum (fun j => z.originalDomination y j E)
    _ = Measure.sum (fun i : Fin N => z.row i.val) := by
      ext E hE
      simp only [Measure.sum_apply _ hE]
      conv_rhs => rw [tsum_fintype,Fin.sum_univ_eq_sum_range (fun k : ℕ => z.row k E)]
      apply tsum_eq_sum
      intro j hj
      simp [hzeroRow j (le_of_not_gt (fun hj' => hj (Finset.mem_range.mpr hj')))]
    _ ≤ Measure.sum (fun i : Fin N => P (e i.val)) := by
      intro E
      simp only [Measure.sum_apply_of_countable]
      apply ENNReal.tsum_le_tsum
      intro i
      rw [he i.val]
      exact (le_add_of_nonneg_right (bot_le : (0 : Measure S) ≤ rest i.val) :
        z.row i.val ≤ w i.val) E


private theorem weightedCover_ac_unweighted
    {N : ℕ} (v : Fin N → Measure S) (w : Fin N → ℝ≥0∞) :
    Measure.sum (fun i => w i • v i) ≪ Measure.sum v := by
  intro E hE
  rw [Measure.sum_apply_of_countable] at hE ⊢
  apply ENNReal.tsum_eq_zero.mpr
  intro i
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.tsum_eq_zero.mp hE i,mul_zero]

theorem rankBound_from_controller_cover
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ → Set X} (hR : ∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (hAnti : Antitone R) (z : DisjointLabelRows P p μ (fun j => R (j+1)))
    {y : Y} (hy : ∀ j, z.row j ≪ P y)
    {N : ℕ} (v : Fin N → Y) (hv : ∀ i, IdealAffineExtreme P (v i))
    (hac : P y ≪ Measure.sum (fun i => P (v i))) :
    μ (R (N+1)) = 0 := by
  by_contra hn
  let B := R (N+1)
  have hB : MeasurableSet B := (hR (N+1)).1
  let C (j : Fin (N+1)) := z.carrier j.val
  let u (j : Fin (N+1)) := (z.row j.val).restrict (p ⁻¹' B)
  have hu (j : Fin (N+1)) : SupportedBaseRow P p μ B (C j) (u j) :=
    (z.supported j.val).localize hp hB (hAnti (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)))
  have h := traceCover_card hp μ hB (bot_lt_iff_ne_bot.mpr hn) C
    (fun j => z.carrier_measurable j.val) (fun i j hij => z.disjoint (fun e => hij (Fin.ext e))) u
    (fun j => ⟨(hu j).1.2,(hu j).2⟩) (fun i => P (v i)) (fun i => hP (v i))
    (fun i => (idealExtreme_iff_trace P hp μ hP hFull _).mp (hv i))
    (fun j => Measure.restrict_le_self.absolutelyContinuous.trans ((hy j.val).trans hac))
  exact (Nat.not_succ_le_self N) h

def GeneratedSignedIdeal (P : Y → Measure S) (D : Y → Prop) : Set (SignedMeasure S) :=
  {s | ∃ (n : ℕ) (e : Fin n → Y) (w : Fin n → ℝ≥0∞),
    (∀ i, D (e i)) ∧ (∀ i, w i ≠ ∞) ∧ s.totalVariation ≤ Measure.sum (fun i => w i • P (e i))}

def FiniteExtremeDominators (P : Y → Measure S) (N : ℕ) : Prop :=
  ∃ e : Fin N → Y, (∀ i, IdealAffineExtreme P (e i)) ∧ ∀ y, P y ≤ Measure.sum (fun i => P (e i))

private theorem totalVariation_positive_conversion (v : Measure S) [IsFiniteMeasure v] :
    v.toSignedMeasure.totalVariation = v := by
  let J : JordanDecomposition S := ⟨v,0,Measure.MutuallySingular.zero_right⟩
  have hJ : v.toSignedMeasure.toJordanDecomposition = J := by
    apply SignedMeasure.toJordanDecomposition_eq
    symm
    change v.toSignedMeasure - (0 : Measure S).toSignedMeasure = v.toSignedMeasure
    rw [Measure.toSignedMeasure_zero,sub_zero]
  change v.toSignedMeasure.toJordanDecomposition.posPart +
    v.toSignedMeasure.toJordanDecomposition.negPart = v
  rw [hJ]
  exact add_zero v

private theorem generatedSignedIdeal_of_dominators (P : Y → Measure S)
    {N : ℕ} (h : FiniteExtremeDominators P N) :
    GeneratedSignedIdeal P (fun _ => True) =
      GeneratedSignedIdeal P (IdealAffineExtreme P) := by
  obtain ⟨e,he,hP⟩ := h
  ext s
  constructor
  · rintro ⟨n,v,w,_,hw,hs⟩
    let a : ℝ≥0∞ := ∑' i, w i
    let b := Measure.sum (fun i => P (e i))
    have hafin : a ≠ ∞ := by
      unfold a
      rw [tsum_fintype]
      exact ENNReal.sum_ne_top.mpr (fun i _ => hw i)
    refine ⟨N,e,fun _ => a,he,fun _ => hafin,hs.trans ?_⟩
    intro E
    rw [Measure.sum_apply_of_countable,Measure.sum_apply_of_countable]
    simp only [Measure.smul_apply,smul_eq_mul]
    calc
      _ ≤ ∑' i, w i * b E := by
        apply ENNReal.tsum_le_tsum
        intro i
        exact mul_le_mul_of_nonneg_left (hP (v i) E) bot_le
      _ = _ := by
        simp only [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,Measure.sum_apply_of_countable,a,b]
  · rintro ⟨n,v,w,_,hw,hs⟩
    exact ⟨n,v,w,fun _ => trivial,hw,hs⟩

theorem algebraicIdeals_rank_exact
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ) :
    ∃ R : ℕ → Set X, Antitone R ∧
      (∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      ((GeneratedSignedIdeal P (fun _ => True) = GeneratedSignedIdeal P (IdealAffineExtreme P)) ↔
        ∃ N : ℕ, ∀ᵐ x ∂μ, profileRank R x ≤ (N : ℕ∞)) ∧
      ∀ N : ℕ, FiniteExtremeDominators P N ↔ ∀ᵐ x ∂μ, profileRank R x ≤ (N : ℕ∞) := by
  classical
  obtain ⟨R,hAnti,hR,z,_⟩ := maximalDisjointLabelRows P hp μ hP hFull
  obtain ⟨y,hy⟩ := commonController_forLabelRows P hp μ hP hFull z
  have hfinite (N : ℕ) : μ (R (N+1)) = 0 ↔ ∀ᵐ x ∂μ, profileRank R x ≤ (N : ℕ∞) := by
    rw [ae_iff]
    have he : {x | ¬ (profileRank R x ≤ (N : ℕ∞))} = R (N+1) := by
      ext x
      rw [Set.mem_ofPred_eq,not_le,← profileRank_threshold hAnti x N]
      let lemmaTop (a : ℕ∞) : (N : ℕ∞) < a ↔ ((N+1 : ℕ) : ℕ∞) ≤ a :=
        ENat.recTopCoe (iff_of_true (ENat.natCast_lt_top _) le_top) (fun m => by
          norm_cast) a
      exact lemmaTop _
    rw [he]
  refine ⟨R,hAnti,hR,⟨?_,?_⟩,fun N => ⟨?_,?_⟩⟩
  · intro he
    have hyI : (P y).toSignedMeasure ∈ GeneratedSignedIdeal P (fun _ => True) := by
      refine ⟨1,fun _ => y,fun _ => 1,fun _ => trivial,fun _ => by simp,?_⟩
      rw [totalVariation_positive_conversion]
      simp only [one_smul,Measure.sum_fintype,Fin.sum_const,le_rfl]
    rw [he] at hyI
    obtain ⟨N,e,w,he,_,hw⟩ := hyI
    rw [totalVariation_positive_conversion] at hw
    exact ⟨N,(hfinite N).mp (rankBound_from_controller_cover P hp μ hP hFull hR hAnti z hy e he
      (hw.absolutelyContinuous.trans (weightedCover_ac_unweighted _ w)))⟩
  · rintro ⟨N,hN⟩
    exact generatedSignedIdeal_of_dominators P
      (boundedRank_extremeDominators P hp μ hP hFull hR N ((hfinite N).mpr hN))
  · rintro ⟨e,he,h⟩
    exact (hfinite N).mp (rankBound_from_controller_cover P hp μ hP hFull hR hAnti z hy e he
      (h y).absolutelyContinuous)
  · intro hN
    exact boundedRank_extremeDominators P hp μ hP hFull hR N ((hfinite N).mpr hN)

theorem essSup_enat_le_nat_iff {r : X → ℕ∞} (μ : Measure X) (N : ℕ) :
    essSup r μ ≤ (N : ℕ∞) ↔ ∀ᵐ x ∂μ, r x ≤ (N : ℕ∞) := by
  constructor
  · intro h
    have hn : ((N : ℕ) : ℕ∞) < ((N+1 : ℕ) : ℕ∞) := by exact_mod_cast (Nat.lt_succ_self N)
    filter_upwards [ae_lt_of_essSup_lt (h.trans_lt hn)] with x hx
    have hcrit (a : ℕ∞) : a < ((N+1 : ℕ) : ℕ∞) ↔ a ≤ (N : ℕ∞) :=
      ENat.recTopCoe (by simp [not_le.mpr (ENat.natCast_lt_top _)]) (fun k => by norm_cast; exact Nat.lt_succ_iff) a
    exact (hcrit _).mp hx
  · exact essSup_le_of_ae_le _

theorem algebraicIdeals_essSup_exact
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ) :
    ∃ R : ℕ → Set X, Antitone R ∧
      (∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      ((GeneratedSignedIdeal P (fun _ => True) = GeneratedSignedIdeal P (IdealAffineExtreme P)) ↔
        essSup (profileRank R) μ ≠ ⊤) ∧
      (∀ N : ℕ, FiniteExtremeDominators P N ↔ essSup (profileRank R) μ ≤ (N : ℕ∞)) ∧
      (essSup (profileRank R) μ ≠ ⊤ → ∃ N : ℕ,
        IsLeast {n | FiniteExtremeDominators P n} N ∧ (N : ℕ∞) = essSup (profileRank R) μ) := by
  obtain ⟨R,hR,hLv,hI,hN⟩ := algebraicIdeals_rank_exact P hp μ hP hFull
  have eqN (N : ℕ) := (hN N).trans (essSup_enat_le_nat_iff μ N).symm
  refine ⟨R,hR,hLv,hI.trans ⟨?_,?_⟩,eqN,?_⟩
  · rintro ⟨N,hN⟩
    exact ne_top_of_le_ne_top (ENat.natCast_lt_top N).ne (essSup_le_of_ae_le _ hN)
  · intro h
    refine ⟨(essSup (profileRank R) μ).toNat,(essSup_enat_le_nat_iff μ _).mp ?_⟩
    rw [ENat.natCast_toNat h]
  · intro h
    generalize he : essSup (profileRank R) μ = k at *
    refine ⟨k.toNat,⟨?_,?_⟩,ENat.natCast_toNat h⟩
    · exact (eqN _).mpr ((ENat.natCast_toNat h).symm.le)
    · intro n hn
      have hkn := (eqN n).mp hn
      exact ENat.toNat_le_of_le_natCast hkn

#print axioms algebraicIdeals_essSup_exact
#print axioms idealExtreme_iff_trace
#print axioms traceCover_card
#print axioms commonController_forLabelRows
#print axioms boundedRank_extremeDominators
#print axioms rankBound_from_controller_cover
#print axioms algebraicIdeals_rank_exact

end InvariantsAndUniversality.MeasureGeometry
