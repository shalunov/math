import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Balancing a homogeneous system of errors. Minimize squared error on the
closure of the attainable errors. A nonzero minimum would allow a uniform
decrease by shrinking the radii outside the positive part. Finally normalize
radii and use the boundary hypothesis to exclude zero coordinates. -/

namespace PlanarHost
open Filter Topology Finset

universe u
variable {V : Type u} [Fintype V]

namespace Balance

/-- Hypotheses for balancing. In the packing application, a coordinate is
the actual angle sum at a vertex minus the desired angle sum. -/
structure System (E : (V → ℝ) → V → ℝ) : Prop where
  cont : ∀ r, (∀ i, 0 < r i) → ContinuousAt E r
  zero : ∀ r, (∀ i, 0 < r i) → ∑ i, E r i = 0
  scale : ∀ r, (∀ i, 0 < r i) → ∀ t : ℝ, 0 < t → E (fun i => t*r i) = E r
  mono : ∀ r s, (∀ i, 0 < r i) → (∀ i, r i ≤ s i) → ∀ i, r i = s i → E r i ≤ E s i
  edge : ∀ (r : V → ℝ) (s : Finset V), s.Nonempty → s ≠ univ → (∀ i, 0 ≤ r i) →
    (∀ i, i ∈ s ↔ 0 < r i) → ∀ a : ℕ → V → ℝ, (∀ n i, 0 < a n i) → Tendsto a atTop (𝓝 r) →
      ∃ b : ℝ, b < 0 ∧ Tendsto (fun n => ∑ i ∈ s, E (a n) i) atTop (𝓝 b)

noncomputable def energy (e : V → ℝ) : ℝ := ∑ i, (e i)^2

theorem energy_continuous : Continuous (energy (V := V)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

/-- Moving total error δ across a gap of at least 2δ lowers the squared
error by at least 2δ². No differentiability is required. -/
private theorem energy_drop {a b : V → ℝ} {δ : ℝ} (s : Finset V)
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0)
    (hi : ∀ i ∈ s, 3*δ ≤ a i ∧ b i ≤ a i)
    (ho : ∀ i ∉ s, a i ≤ δ ∧ a i ≤ b i)
    (drop : ∑ i ∈ s, b i = (∑ i ∈ s, a i) - δ) :
    energy b + 2 * δ^2 ≤ energy a := by
  classical
  have loss : ∑ i ∈ s, (a i - b i) = δ := by rw [sum_sub_distrib, drop]; ring
  have gain : ∑ i ∈ sᶜ, (b i - a i) = δ := by
    rw [sum_sub_distrib]
    linarith only [sum_add_sum_compl s a, sum_add_sum_compl s b, ha, hb, drop]
  have inside : 5*δ*δ ≤ ∑ i ∈ s, ((a i)^2 - (b i)^2) := by
    calc
      _ = ∑ i ∈ s, 5*δ*(a i - b i) := by rw [← mul_sum, loss]
      _ ≤ _ := by
        apply sum_le_sum
        intro i h
        have he : a i - b i ≤ δ := by
          rw [← loss]
          exact single_le_sum (fun j hj => sub_nonneg.mpr (hi j hj).2) h
        have := mul_nonneg (show 0 ≤ a i + b i - 5*δ by linarith [(hi i h).1])
          (sub_nonneg.mpr (hi i h).2)
        linarith only [this]
  have outside : ∑ i ∈ sᶜ, ((b i)^2 - (a i)^2) ≤ 3*δ*δ := by
    calc
      _ ≤ ∑ i ∈ sᶜ, 3*δ*(b i - a i) := by
        apply sum_le_sum
        intro i h
        have he : b i - a i ≤ δ := by
          rw [← gain]
          exact single_le_sum (fun j hj => sub_nonneg.mpr (ho j (mem_compl.mp hj)).2) h
        have := mul_nonneg (show 0 ≤ 3*δ - (a i + b i) by
          linarith [(ho i (mem_compl.mp h)).1]) (sub_nonneg.mpr (ho i (mem_compl.mp h)).2)
        linarith only [this]
      _ = _ := by rw [← mul_sum, gain]
  unfold energy
  rw [sum_sub_distrib] at inside outside
  linarith only [inside, outside, sum_add_sum_compl s (fun i => (a i)^2),
    sum_add_sum_compl s (fun i => (b i)^2)]

variable {E : (V → ℝ) → V → ℝ}

private theorem improve (sys : System E) (s : Finset V) (hne : s.Nonempty) (hproper : s ≠ univ)
    (r : V → ℝ) (hr : ∀ i, 0 < r i) {δ : ℝ} (hd : 0 < δ)
    (hi : ∀ i ∈ s, 3*δ ≤ E r i) (ho : ∀ i ∉ s, E r i ≤ δ) :
    ∃ q : V → ℝ, (∀ i, 0 < q i) ∧ energy (E q) + 2*δ^2 ≤ energy (E r) := by
  classical
  let w (t : ℝ) (i : V) := if i ∈ s then r i else t * r i
  have wp (t : ℝ) (ht : 0 < t) (i : V) : 0 < w t i := by
    unfold w
    split
    · exact hr i
    · exact mul_pos ht (hr i)
  have wc : Continuous w := by
    apply continuous_pi
    intro i
    by_cases h : i ∈ s
    · simp only [w, ite_eq_left h]
      exact continuous_const
    · simp only [w, ite_eq_right h]
      exact continuous_id.mul continuous_const
  let u (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have up (n : ℕ) : 0 < u n := by unfold u; positivity
  have ut : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ws (i : V) : i ∈ s ↔ 0 < w 0 i := by
    by_cases h : i ∈ s <;> simp [w, h, hr i]
  have wn (i : V) : 0 ≤ w 0 i := by
    by_cases h : i ∈ s <;> simp [w, h, (hr i).le]
  obtain ⟨b,hb,hlim⟩ := sys.edge (w 0) s hne hproper wn ws (w ∘ u)
    (fun n => wp _ (up n)) ((wc.tendsto _).comp ut)
  obtain ⟨n,hneg,hsmall⟩ := ((hlim.eventually_lt_const hb).and
    (ut.eventually_lt_const zero_lt_one)).exists
  let total (t : ℝ) := ∑ i ∈ s, E (w t) i
  have tc : ContinuousOn total (Set.Icc (u n) 1) := by
    intro t ht
    have hct := (sys.cont _ (wp t ((up n).trans_le ht.1))).comp (wc.continuousAt (x := t))
    exact ((show Continuous (fun e : V → ℝ => ∑ i ∈ s, e i) from
      continuous_finsetSum _ fun i _ => continuous_apply i).continuousAt.comp hct).continuousWithinAt
  have htotal : 3*δ ≤ ∑ i ∈ s, E r i := by
    obtain ⟨j,hj⟩ := hne
    exact (hi j hj).trans (single_le_sum (fun i h => by linarith [hi i h]) hj)
  have hstart : total (u n) < 0 := hneg
  have hone : total 1 = ∑ i ∈ s, E r i := by
    have w1 : w 1 = r := by funext i; simp [w]
    unfold total
    rw [w1]
  obtain ⟨t, ht, drop⟩ := intermediate_value_Icc hsmall.le tc
    (show (∑ i ∈ s, E r i) - δ ∈ Set.Icc (total (u n)) (total 1) by
      constructor <;> linarith)
  have hp := (up n).trans_le ht.1
  refine ⟨w t, wp t hp, energy_drop s (sys.zero _ hr) (sys.zero _ (wp t hp)) ?_ ?_ drop⟩
  · intro i hit
    refine ⟨hi i hit, sys.mono (w t) r (wp t hp) ?_ i (by simp [w, hit])⟩
    intro j
    have hm := mul_le_of_le_one_left (hr j).le ht.2
    unfold w
    split <;> simp [hm]
  · intro i hit
    refine ⟨ho i hit, ?_⟩
    rw [← sys.scale r hr t hp]
    refine sys.mono _ _ (fun j => mul_pos hp (hr j)) ?_ i (by simp [w, hit])
    intro j
    have hm := mul_le_of_le_one_left (hr j).le ht.2
    unfold w
    split <;> simp [hm]

/-- A closed nonempty set of error vectors has a minimum-energy point.
A sublevel set sits inside an explicitly bounded box. -/
private theorem minimum (S : Set (V → ℝ)) (hc : IsClosed S) (hne : S.Nonempty) :
    ∃ e ∈ S, ∀ a ∈ S, energy e ≤ energy a := by
  obtain ⟨a, ha⟩ := hne
  let B := energy a + 1
  let box : Set (V → ℝ) := Set.Icc (fun _ => -B) (fun _ => B)
  have sub (x : V → ℝ) (h : energy x ≤ energy a) : x ∈ box := by
    have hsq (i : V) : (x i)^2 ≤ energy a :=
      (single_le_sum (s := univ) (f := fun j => (x j)^2)
        (fun j _ => sq_nonneg _) (mem_univ i)).trans h
    constructor
    · intro i
      change - (energy a + 1) ≤ x i
      nlinarith only [hsq i, sq_nonneg (x i + 1), sq_nonneg (x i)]
    · intro i
      change x i ≤ energy a + 1
      nlinarith only [hsq i, sq_nonneg (x i - 1), sq_nonneg (x i)]
  have hbox : IsCompact box := isCompact_Icc
  have hm : a ∈ box ∩ S := ⟨sub a le_rfl, ha⟩
  obtain ⟨e, he, hmin⟩ := (hbox.inter_right hc).exists_isMinOn ⟨a, hm⟩
    energy_continuous.continuousOn
  refine ⟨e, he.2, fun x hx => ?_⟩
  rcases le_total (energy x) (energy a) with h|h
  · exact hmin ⟨sub x h, hx⟩
  · exact (hmin hm).trans h

private theorem zero_closure (sys : System E) :
    (0 : V → ℝ) ∈ closure (E '' {r | ∀ i, 0 < r i}) := by
  classical
  let S := E '' {r | ∀ i, 0 < r i}
  have hs : S.Nonempty := ⟨E (fun _ => 1), fun _ => 1, fun _ => zero_lt_one, rfl⟩
  obtain ⟨e, he, hmin⟩ := minimum (closure S) isClosed_closure hs.closure
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp he
  have hz : ∑ i, e i = 0 := by
    have h : Continuous (fun b : V → ℝ => ∑ i, b i) :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    have hzero : (fun b : V → ℝ => ∑ i, b i) ∘ v = fun _ => 0 := by
      funext n
      dsimp
      obtain ⟨r, hr, hrv⟩ := hv n
      rw [← hrv]
      exact sys.zero r hr
    have hl := (h.tendsto _).comp hvlim
    rw [hzero] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  let s := univ.filter (fun i => 0 < e i)
  have mem (i : V) : i ∈ s ↔ 0 < e i := by simp [s]
  by_cases hne : s.Nonempty
  · have hp : s ≠ univ := by
      intro h
      have hpos : 0 < ∑ i ∈ s, e i := sum_pos (fun i hi => (mem i).mp hi) hne
      rw [h, hz] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨j,hj,hjmin⟩ := exists_min_image s e hne
    let δ := e j / 4
    have hd : 0 < δ := div_pos ((mem j).mp hj) (by norm_num)
    have hi : ∀ᶠ n in atTop, ∀ i ∈ s, 3*δ ≤ v n i := by
      refine (eventually_all_finset s).mpr fun i h =>
        ((tendsto_pi_nhds.mp hvlim i).eventually_const_lt ?_).mono fun n hh => hh.le
      unfold δ
      linarith [hjmin i h, (mem j).mp hj]
    have ho : ∀ᶠ n in atTop, ∀ i ∉ s, v n i ≤ δ := by
      refine eventually_all.mpr fun i => ?_
      by_cases h : i ∈ s
      · exact Eventually.of_forall fun _ hn => (hn h).elim
      have hnp : e i ≤ 0 := le_of_not_gt (mt (mem i).mpr h)
      exact ((tendsto_pi_nhds.mp hvlim i).eventually_lt_const (hnp.trans_lt hd)).mono
        fun _ hn _ => hn.le
    have helim : Tendsto (fun n => energy (v n)) atTop (𝓝 (energy e)) :=
      (energy_continuous.tendsto _).comp hvlim
    have hclose := helim.eventually_lt_const
      (show energy e < energy e + 2*δ^2 from lt_add_of_pos_right _ (by positivity))
    obtain ⟨n, hni, hno, hn⟩ := (hi.and (ho.and hclose)).exists
    obtain ⟨r, hr, hrv⟩ := hv n
    rw [← hrv] at hni hno hn
    obtain ⟨q, hq, heq⟩ := improve sys s hne hp r hr hd hni hno
    have hqmem : E q ∈ S := ⟨q, hq, rfl⟩
    have hemin := hmin (E q) (subset_closure hqmem)
    exfalso
    linarith only [hemin, heq, hn]
  · have hnp : ∀ i ∈ univ, e i ≤ 0 := by
      intro i _
      exact le_of_not_gt fun h => hne ⟨i, (mem i).mpr h⟩
    have he0 : e = 0 := funext fun i => (sum_eq_zero_iff_of_nonpos hnp).mp hz i (mem_univ i)
    rw [← he0]
    exact he

/-- Normalize each approximating vector by the sum of its radii. This puts
the radii in a compact box, with their total bounded away from zero. -/
theorem System.solve [Nonempty V] (sys : System E) :
    ∃ r : V → ℝ, (∀ i, 0 < r i) ∧ ∀ i, E r i = 0 := by
  classical
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp (zero_closure sys)
  change ∀ n, ∃ q : V → ℝ, (∀ i, 0 < q i) ∧ E q = v n at hv
  choose q hq hqv using hv
  let R (n : ℕ) := ∑ i, q n i
  have hp (n : ℕ) : 0 < R n := sum_pos (fun i _ => hq n i) univ_nonempty
  let w (n : ℕ) (i : V) := (R n)⁻¹ * q n i
  have wp (n : ℕ) (i : V) : 0 < w n i := mul_pos (inv_pos.mpr (hp n)) (hq n i)
  have ws (n : ℕ) : ∑ i, w n i = 1 := by
    unfold w
    rw [← mul_sum]
    exact inv_mul_cancel₀ (hp n).ne'
  have wb (n : ℕ) : w n ∈ Set.Icc (fun _ : V => (0 : ℝ)) (fun _ => 1) := by
    refine ⟨fun i => (wp n i).le, fun i => ?_⟩
    exact (single_le_sum (fun j _ => (wp n j).le) (mem_univ i)).trans_eq (ws n)
  obtain ⟨r, hr, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq wb
  have total : ∑ i, r i = 1 := by
    have h : Continuous (fun b : V → ℝ => ∑ i, b i) :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    have hsum : (fun b : V → ℝ => ∑ i, b i) ∘ (w ∘ φ) = fun _ => 1 := funext fun n => ws (φ n)
    have hl := (h.tendsto _).comp hlim
    rw [hsum] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  have heq : E ∘ (w ∘ φ) = v ∘ φ := by
    funext n
    exact (sys.scale _ (hq (φ n)) _ (inv_pos.mpr (hp (φ n)))).trans (hqv _)
  have helim : Tendsto (E ∘ (w ∘ φ)) atTop (𝓝 0) := by
    rw [heq]
    exact hvlim.comp hφ.tendsto_atTop
  have hrp : ∀ i, 0 < r i := by
    let s := univ.filter (fun i => 0 < r i)
    have mem (i : V) : i ∈ s ↔ 0 < r i := by simp [s]
    have hne : s.Nonempty := by
      by_contra h
      have hle : ∑ i, r i ≤ 0 := sum_nonpos fun i _ =>
        le_of_not_gt fun hi => h ⟨i, (mem i).mpr hi⟩
      linarith only [hle, total]
    by_cases hsu : s = univ
    · exact fun i => (mem i).mp (hsu.symm ▸ mem_univ i)
    obtain ⟨b, hb, hblim⟩ := sys.edge r s hne hsu hr.1 mem (w ∘ φ) (fun n => wp (φ n)) hlim
    have hsum : Continuous (fun e : V → ℝ => ∑ i ∈ s, e i) :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    have hzero : Tendsto (fun n => ∑ i ∈ s, E ((w ∘ φ) n) i) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (hsum.tendsto _).comp helim
    exact (hb.ne (tendsto_nhds_unique hblim hzero)).elim
  have hsol := tendsto_nhds_unique ((sys.cont _ hrp).tendsto.comp hlim) helim
  exact ⟨r, hrp, fun i => congrFun hsol i⟩

end Balance

/-- A positive solution for a homogeneous monotone system of zero-sum errors.
The edge hypothesis is imposed only for nonempty proper support. -/
theorem balance [Nonempty V] (E : (V → ℝ) → V → ℝ)
    (cont : ∀ r, (∀ i, 0 < r i) → ContinuousAt E r)
    (zero : ∀ r, (∀ i, 0 < r i) → ∑ i, E r i = 0)
    (scale : ∀ r, (∀ i, 0 < r i) → ∀ t : ℝ, 0 < t → E (fun i => t*r i) = E r)
    (mono : ∀ r s, (∀ i, 0 < r i) → (∀ i, r i ≤ s i) → ∀ i, r i = s i → E r i ≤ E s i)
    (edge : ∀ (r : V → ℝ) (s : Finset V), s.Nonempty → s ≠ univ → (∀ i, 0 ≤ r i) →
      (∀ i, i ∈ s ↔ 0 < r i) → ∀ a : ℕ → V → ℝ, (∀ n i, 0 < a n i) → Tendsto a atTop (𝓝 r) →
        ∃ b : ℝ, b < 0 ∧ Tendsto (fun n => ∑ i ∈ s, E (a n) i) atTop (𝓝 b)) :
    ∃ r : V → ℝ, (∀ i, 0 < r i) ∧ ∀ i, E r i = 0 :=
  Balance.System.solve ⟨cont, zero, scale, mono, edge⟩

end PlanarHost
