module

public import FreePhysicalPair

@[expose] public section

noncomputable section
open MeasureTheory Set Finset Filter
open scoped ENNReal Classical Topology

namespace Paper3.FreePair.Circle

def shifted (L r t : ℝ) : ℝ := if t+r ≤ L then t+r else t+r-L
def window (L r a : ℝ) : Set ℝ := Ico (a-r) a ∪ Ico (a+L-r) (a+L)
def step (L r a t : ℝ) : ℝ := if t ∈ window L r a then 1 else 0
def F (L r : ℝ) (w : Loop) : ℝ := ∫ t in Ico (0:ℝ) L, (1-pair w (t,shifted L r t))/2

theorem window_meas (L r a : ℝ) : MeasurableSet (window L r a) :=
  measurableSet_Ico.union measurableSet_Ico

theorem forward_window {L r t a : ℝ} (ht : t ∈ Ico 0 L) (ha : a ∈ Ioo 0 L) (h : t+r ≤ L) :
    t ∈ window L r a ↔ a ∈ Ioc t (t+r) := by
  rcases ht with ⟨ht₀,ht₁⟩
  rcases ha with ⟨ha₀,ha₁⟩
  simp only [window,Set.mem_union,Set.mem_Ico,Set.mem_Ioc]
  constructor
  · rintro (h₀|h₁)
    · exact ⟨h₀.2,by linarith [h₀.1]⟩
    · exfalso
      linarith [h₁.1]
  · rintro ⟨h₀,h₁⟩
    exact Or.inl ⟨by linarith, h₀⟩

theorem wrapped_window {L r t a : ℝ} (ht : t ∈ Ico 0 L) (ha : a ∈ Ioo 0 L)
    (_hr : r ≤ L) (h : L < t+r) :
    t ∈ window L r a ↔ ¬ a ∈ Ioc (t+r-L) t := by
  rcases ht with ⟨ht₀,ht₁⟩
  rcases ha with ⟨ha₀,ha₁⟩
  simp only [window,Set.mem_union,Set.mem_Ico,Set.mem_Ioc,not_and_or,not_lt,not_le]
  constructor
  · rintro (hj|hj)
    · exact Or.inr hj.2
    · exact Or.inl (by linarith [hj.1])
  · rintro (hj|hj)
    · exact Or.inr ⟨by linarith,by linarith⟩
    · exact Or.inl ⟨by linarith,hj⟩

theorem wrap_pair (k : ℕ) (b : Bool) (u : Fin (2*k) → ℝ) {L r t : ℝ}
    (hr : r ∈ Icc 0 L) (ht : t ∈ Ico 0 L) (hu : ∀ i, u i ∈ Ioo 0 L) :
    pair (encode k b u) (t,shifted L r t) = ∏ i, (1 - 2*step L r (u i) t) := by
  by_cases h : t+r ≤ L
  · rw [shifted,if_pos h,pair_encode k b u (by linarith [hr.1])]
    apply Finset.prod_congr rfl
    intro i _
    rw [tick, step, forward_window ht (hu i) h]
    split <;> norm_num
  · have hw : t+r-L ≤ t := by linarith [hr.2]
    rw [shifted,if_neg h, show pair (encode k b u) (t,t+r-L) =
      pair (encode k b u) (t+r-L,t) from mul_comm .., pair_encode k b u hw]
    have hx : (∏ i, tick (t+r-L) t (u i)) = ∏ i, -tick (t+r-L) t (u i) := by
      symm
      have hh (i : Fin (2*k)) :
          -tick (t+r-L) t (u i) = (-1:ℝ) * tick (t+r-L) t (u i) := by ring
      simp_rw [hh]
      simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rw [pow_mul,neg_sq]
      simp
    rw [hx]
    apply Finset.prod_congr rfl
    intro i _
    rw [tick, step, wrapped_window ht (hu i) hr.2 (lt_of_not_ge h)]
    split <;> rename_i hp <;> norm_num [hp]

theorem integral_step {L r a : ℝ} (hr : r ∈ Icc 0 L) (ha : a ∈ Ioo 0 L) :
    (∫ t in Ico (0:ℝ) L, step L r a t) = r := by
  have hstep : step L r a = (window L r a).indicator (fun _ => (1:ℝ)) := by
    funext t
    by_cases ht : t ∈ window L r a <;> simp [step,ht]
  rw [hstep, setIntegral_indicator (window_meas _ _ _)]
  by_cases h : r ≤ a
  · have he : Ico (0:ℝ) L ∩ window L r a = Ico (a-r) a := by
      ext t
      simp only [window, mem_inter_iff,Set.mem_union,Set.mem_Ico]
      constructor
      · rintro ⟨ht, ha'|ha'⟩
        · exact ha'
        · exfalso; linarith [ht.2,ha'.1]
      · intro ht
        exact ⟨⟨by linarith [ht.1],by linarith [ht.2,ha.2]⟩,Or.inl ht⟩
    rw [he]
    simp [Measure.real, Real.volume_Ico, show a - (a-r) = r by ring,
      ENNReal.toReal_ofReal hr.1]
  · have h₀ : a + L-r < L := by linarith
    have h₁ : a ≤ a+L-r := by linarith [hr.2]
    have he : Ico (0:ℝ) L ∩ window L r a = Ico 0 a ∪ Ico (a+L-r) L := by
      ext t
      simp only [window,mem_inter_iff,Set.mem_union,Set.mem_Ico]
      constructor
      · rintro ⟨ht, ha'|ha'⟩
        · exact Or.inl ⟨ht.1,ha'.2⟩
        · exact Or.inr ⟨ha'.1,ht.2⟩
      · rintro (ht|ht)
        · exact ⟨⟨ht.1,ht.2.trans ha.2⟩,Or.inl ⟨by linarith [ht.1],ht.2⟩⟩
        · exact ⟨⟨by linarith [ha.1,ht.1],ht.2⟩, Or.inr ⟨ht.1,by linarith [ht.2,ha.1]⟩⟩
    rw [he]
    have hd : Disjoint (Ico (0:ℝ) a) (Ico (a+L-r) L) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      exact (not_lt_of_ge (h₁.trans hx'.1)) hx.2
    simp only [setIntegral_const,smul_eq_mul,mul_one,Measure.real]
    rw [measure_union hd measurableSet_Ico, Real.volume_Ico, Real.volume_Ico,
      ← ENNReal.ofReal_add (by linarith [ha.1]) (by linarith),
      ENNReal.toReal_ofReal (by linarith [ha.1])]
    ring

theorem pair_cost_le_sum {ι : Type*} [Fintype ι] (h : ι → Prop) [DecidablePred h] :
    (1 - ∏ i, (1 - 2*(if h i then (1:ℝ) else 0)))/2 ≤ ∑ i, if h i then 1 else 0 := by
  let f : ι → ℝ := fun i => if h i then 1 else 0
  have hf (i : ι) : 0 ≤ f i := by dsimp [f]; split <;> norm_num
  change (1 - ∏ i, (1-2*f i))/2 ≤ ∑ i, f i
  by_cases hex : ∃ i, h i
  · obtain ⟨i, hi⟩ := hex
    have hsum : 1 ≤ ∑ j, f j := by
      have hh := Finset.single_le_sum (s:=univ) (f:=f) (fun j _ => hf j) (mem_univ i)
      rw [show f i = 1 by simp [f,hi]] at hh
      exact hh
    have hb : |∏ j, (1-2*f j)| = 1 := by
      rw [Finset.abs_prod]
      have hy (j : ι) : |1-2*f j| = 1 := by dsimp [f]; split <;> norm_num
      simp only [hy,Finset.prod_const_one]
    linarith [(abs_le.mp (le_of_eq hb)).1]
  · have hh (j : ι) : ¬ h j := fun hj => hex ⟨j,hj⟩
    simp [f,hh]

theorem pair_cost_exact {ι : Type*} [Fintype ι] (h : ι → Prop) [DecidablePred h]
    (huniq : ∀ i j, h i → h j → i = j) :
    (1 - ∏ i, (1 - 2*(if h i then (1:ℝ) else 0)))/2 = ∑ i, if h i then 1 else 0 := by
  let f : ι → ℝ := fun i => if h i then 1 else 0
  change (1 - ∏ i, (1-2*f i))/2 = ∑ i, f i
  by_cases hex : ∃ i, h i
  · obtain ⟨i, hi⟩ := hex
    have hh (j : ι) (hne : j ≠ i) : ¬ h j := fun hj => hne (huniq _ _ hj hi)
    rw [Finset.sum_eq_single i,Finset.prod_eq_single i]
    · norm_num [f,hi]
    · exact fun j _ hne => by simp [f,hh j hne]
    · simp
    · exact fun j _ hne => by simp [f,hh j hne]
    · simp
  · have hh (j : ι) : ¬ h j := fun hj => hex ⟨j,hj⟩
    simp [f,hh]

theorem integral_steps (k : ℕ) (u : Fin (2*k) → ℝ) {L r : ℝ} (hr : r ∈ Icc 0 L)
    (hu : ∀ i, u i ∈ Ioo 0 L) :
    (∫ t in Ico (0:ℝ) L, ∑ i, step L r (u i) t) = r * (2*k : ℕ) := by
  have hi (i : Fin (2*k)) : IntegrableOn (step L r (u i)) (Ico 0 L) := by
    exact ((integrableOn_const (by simp : volume (Ico (0:ℝ) L) ≠ ⊤)).indicator
      (window_meas L r (u i)))
  rw [integral_finsetSum univ (fun i _ => hi i)]
  have h (i : Fin (2*k)) : (∫ t in Ico (0:ℝ) L, step L r (u i) t) = r :=
    integral_step hr (hu i)
  simp [h,mul_comm]

theorem cost_integ (L r : ℝ) (w : Loop) :
    IntegrableOn (fun t => (1-pair w (t,shifted L r t))/2) (Ico 0 L) := by
  have hs : Measurable (shifted L r) := by
    unfold shifted
    exact Measurable.ite (measurableSet_le (measurable_id.add_const _) measurable_const)
      (measurable_id.add_const _) ((measurable_id.add_const _).sub_const _)
  have hm : Measurable (fun t => pair w (t,shifted L r t)) :=
    pair_meas.comp (f := fun t : ℝ => (w, t, shifted L r t)) (measurable_const.prodMk (measurable_id.prodMk hs))
  refine Integrable.of_bound ((measurable_const.sub hm).div_const _).aestronglyMeasurable 1 ?_
  apply ae_of_all
  intro t
  rw [Real.norm_eq_abs, abs_le]
  have h := abs_le.mp (le_of_eq (pair_abs w (t,shifted L r t)))
  constructor <;> linarith [h.1,h.2]

theorem upper (k : ℕ) (b : Bool) (u : Fin (2*k) → ℝ) {L r : ℝ}
    (hr : r ∈ Icc 0 L) (hu : ∀ i, u i ∈ Ioo 0 L) :
    F L r (encode k b u) ≤ r * (2*k : ℕ) := by
  have hi (i : Fin (2*k)) : IntegrableOn (step L r (u i)) (Ico 0 L) := by
    exact ((integrableOn_const (by simp : volume (Ico (0:ℝ) L) ≠ ⊤)).indicator
      (window_meas L r (u i)))
  rw [← integral_steps k u hr hu]
  apply integral_mono_ae (cost_integ _ _ _) (integrable_finsetSum _ (fun i _ => hi i))
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  rw [wrap_pair k b u hr ht hu]
  exact pair_cost_le_sum (fun i => t ∈ window L r (u i))

theorem exact_of_gap (k : ℕ) (b : Bool) (u : Fin (2*k) → ℝ) {L r : ℝ}
    (hr : r ∈ Icc 0 L) (hu : ∀ i, u i ∈ Ioo 0 L)
    (hzero : ∀ i, r ≤ u i) (hsep : ∀ i j, i ≠ j → r ≤ |u i-u j|) :
    F L r (encode k b u) = r * (2*k : ℕ) := by
  rw [← integral_steps k u hr hu]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  rw [wrap_pair k b u hr ht hu]
  apply pair_cost_exact
  intro i j hi hj
  have hcore (i : Fin (2*k)) (hit : t ∈ window L r (u i)) : t ∈ Ico (u i-r) (u i) := by
    rcases hit with h|h
    · exact h
    · exfalso; linarith [h.1,ht.2,hzero i]
  by_contra hn
  have h := hsep i j hn
  have hx := hcore i hi
  have hy := hcore j hj
  rw [le_abs] at h
  rcases h with h|h <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem ratio_limit (k : ℕ) (b : Bool) (u : Fin (2*k) → ℝ) {L : ℝ}
    (hL : 0 < L) (hu : ∀ i, u i ∈ Ioo 0 L) (hd : Function.Injective u) :
    Tendsto (fun r => F L r (encode k b u)/r) (𝓝[>] 0) (𝓝 ((2*k : ℕ):ℝ)) := by
  have habove : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hlt (a : ℝ) (ha : 0 < a) : ∀ᶠ r : ℝ in 𝓝[>] 0, r < a :=
    nhdsWithin_le_nhds (Iio_mem_nhds ha)
  have hzero : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, r ≤ u i :=
    eventually_all.mpr fun i => (hlt _ (hu i).1).mono (fun _ h => h.le)
  have hsep : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → r ≤ |u i-u j| := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : i = j
    · exact Eventually.of_forall (by simp [he])
    · have hh : 0 < |u i-u j| := abs_pos.mpr (sub_ne_zero.mpr (fun h => he (hd h)))
      exact (hlt _ hh).mono (fun _ h _ => h.le)
  apply tendsto_const_nhds.congr'
  filter_upwards [habove,hlt L hL,hzero,hsep] with r hr hbound hz hs
  rw [exact_of_gap k b u ⟨hr.le,hbound.le⟩ hu hz hs]
  field_simp [hr.ne']

end Paper3.FreePair.Circle

#print axioms Paper3.FreePair.Circle.upper
#print axioms Paper3.FreePair.Circle.ratio_limit

