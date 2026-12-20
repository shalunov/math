module

public import SKStrongSelection
public import SKOriginalPinTail

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Marked
open scoped Classical ENNReal Topology
namespace SK

/-- Strong convergence at any deterministic original pair of physical pins,
not merely at the zero-rooted thermal test. -/
theorem fixed_lag_original_pin_mean_square {Γ β : ℝ} {hg : 0≤Γ} {hb : 0<β}
    {c : ℝ→ℝ} (h : FixedLag hg hb c) {s t : ℝ} (hs : s∈Icc 0 β) (ht : t∈Icc 0 β) :
    Tendsto (fun n : ℕ=>∫ p, (Q p s t-c (|s-t|))^2 ∂annealed n Γ β) atTop (𝓝 0) := by
  have hc : |c (|s-t|)|≤1 := by
    obtain ⟨m,hm,_⟩ := grid_compact hg hb id tendsto_id
    obtain ⟨z,hz,hc⟩ := ((grid_good hm).and (h m hm)).exists
    rw [←hc (time_gap hs ht)]
    exact abs_le.mpr (profile_bound hg hz (time_gap hs ht))
  have hi (n : ℕ) : Integrable (fun p=>(Q p s t-c (|s-t|))^2) (annealed n Γ β) := by
    let _ := annealed_prob hg hb.le n
    exact Integrable.of_bound (((Q_meas n s t).sub measurable_const).pow_const 2).aestronglyMeasurable 4
      (Eventually.of_forall fun p=>distance_cap (Q_cap p s t) hc)
  apply grid_exhaustion (N := id) hg hb tendsto_id
  intro φ hφ m l
  have a := joint_tests (fun _ : Unit=>s) (fun _=>t) hφ.tendsto_atTop l
    (fun _=>hs) (fun _=>ht) (((continuous_apply ()).sub (continuous_const (y:=c (|s-t|)))).pow 2)
  have e : (∫ w,(limitQ Γ hb w s t-c (|s-t|))^2 ∂(m : Measure _))=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h m ⟨φ,hφ.tendsto_atTop,l⟩] with w hw
    change (profile Γ hb w |s-t|-c (|s-t|))^2=0
    rw [hw (time_gap hs ht),sub_self]
    norm_num
  rw [←e]
  refine a.congr fun k=>?_ 
  symm
  exact annealed_integral hg hb.le (hi (φ k))

theorem fixed_lag_original_pin_near {Γ β : ℝ} {hg : 0≤Γ} {hb : 0<β} {c : ℝ→ℝ}
    (h : FixedLag hg hb c) {s t : ℝ} (hs : s∈Icc 0 β) (ht : t∈Icc 0 β) :
    NearReal (fun n=>annealed n Γ β) (fun _ p=>Q p s t) (c (|s-t|)) := by
  have hc : |c (|s-t|)|≤1 := by
    obtain ⟨m,hm,_⟩ := grid_compact hg hb id tendsto_id
    obtain ⟨z,hz,hc⟩ := ((grid_good hm).and (h m hm)).exists
    rw [←hc (time_gap hs ht)]
    exact abs_le.mpr (profile_bound hg hz (time_gap hs ht))
  intro ε hε
  have hz : Tendsto (fun n : ℕ=>ENNReal.ofReal ((∫ p, (Q p s t-c (|s-t|))^2 ∂annealed n Γ β) / ε^2))
      atTop (𝓝 0) := by
    simpa only [zero_div,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((fixed_lag_original_pin_mean_square h hs ht).div_const (ε^2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _=>bot_le)
  intro n
  let _ := annealed_prob hg hb.le n
  have hi : Integrable (fun p=>(Q p s t-c (|s-t|))^2) (annealed n Γ β) :=
    Integrable.of_bound (((Q_meas n s t).sub measurable_const).pow_const 2).aestronglyMeasurable 4
      (Eventually.of_forall fun p=>distance_cap (Q_cap p s t) hc)
  have hi' := hi.div_const (ε^2)
  change annealed n Γ β {p : History n | ε < |Q p s t-c (|s-t|)|} ≤
    ENNReal.ofReal ((∫ p : History n, (Q p s t-c (|s-t|))^2 ∂annealed n Γ β) / ε^2)
  rw [←integral_div]
  apply hi'.measure_le_integral (Eventually.of_forall fun p=>div_nonneg (sq_nonneg _) (sq_nonneg _))
  intro p hp
  apply (le_div_iff₀ (sq_pos_of_pos hε)).2
  rw [one_mul]
  change ε< |Q p s t-c (|s-t|)| at hp
  simpa only [sq_abs] using pow_le_pow_left₀ hε.le hp.le 2

private theorem annealed_real_of_event {Γ β : ℝ} {n : ℕ} (hg : 0≤Γ) (hb : 0<β)
    {E : Set (History n)} (hE : MeasurableSet E) :
    (annealed n Γ β).real E = ∫ g : Sample n,(gibbsLoops (energy g) Γ β).real E ∂disorder n := by
  let _ := annealed_prob hg hb.le n
  have he (m : Measure (History n)) :
      (∫ p, E.indicator (fun _=> (1:ℝ)) p ∂m)=m.real E := by
    rw [integral_indicator hE,setIntegral_const,smul_eq_mul,mul_one]
  rw [←he (annealed n Γ β),annealed_integral hg hb.le ((integrable_const (1:ℝ)).indicator hE)]
  apply integral_congr_ae
  exact Eventually.of_forall fun g=>he _

private theorem physical_window_jumps_meas {n : ℕ} {a b r : ℝ} :
    MeasurableSet {p : History n | (n:ℝ)*r<(Jumps (Ioc a b) p:ℝ)} :=
  measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ=>(k:ℝ))).comp
    (jumps_meas measurableSet_Ioc))

/-- A sufficiently short literal physical window has few jumps per spin
with probability tending to one. The averaged estimate is uniform in
the actual diagonal sample, not a claim about a conditioned trial law. -/
theorem original_annealed_short_window {Γ β a b r : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (ha : 0≤a) (hab : a≤b) (he : b≤β) (hr : 0<r)
    (hw : Γ*(b-a)*(Real.exp 2-1)≤r/2) :
    SmallEvent (fun n=>annealed n Γ β) (fun n=>{p | (n:ℝ)*r<(Jumps (Ioc a b) p:ℝ)}) := by
  have hN : Tendsto (fun n : ℕ=>(r/2)*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hr)
  have hExp : Tendsto (fun n : ℕ=>Real.exp (1-(r/2)*(n:ℝ))) atTop (𝓝 0) := by
    simp_rw [sub_eq_add_neg,Real.exp_add]
    simpa only [Function.comp_def,mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hN).const_mul (Real.exp 1)
  have hE (n : ℕ) :
      (annealed n Γ β).real {p | (n:ℝ)*r<(Jumps (Ioc a b) p:ℝ)}≤Real.exp (1-(r/2)*(n:ℝ)) := by
    rw [annealed_real_of_event hg hb physical_window_jumps_meas]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _=>measureReal_nonneg)
      (integrable_const (Real.exp (1-(r/2)*(n:ℝ)))) (Eventually.of_forall fun g=>?_)).trans_eq ?_
    · have hArc : PhysicalArc β (Ioc a b) (b-a) :=
        direct_arc ha hab he measurableSet_Ioc Ioo_subset_Ioc_self Ioc_subset_Icc_self
      refine (original_pin_window_tail (energy g) hg hb hArc zero_le_one).trans (Real.exp_le_exp.mpr ?_)
      norm_num only [one_mul,one_add_one_eq_two]
      have he := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) n)
      nlinarith only [he]
    · simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
  have hu : Tendsto (fun n : ℕ=>ENNReal.ofReal (Real.exp (1-(r/2)*(n:ℝ)))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hExp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _=>bot_le)
  intro n
  let _ := annealed_prob hg hb.le n
  change annealed n Γ β {p : History n | (n:ℝ)*r<(Jumps (Ioc a b) p:ℝ)}
    ≤ ENNReal.ofReal (Real.exp (1-(r/2)*(n:ℝ)))
  rw [←ENNReal.ofReal_toReal (measure_ne_top (annealed n Γ β)
    {p : History n | (n:ℝ)*r<(Jumps (Ioc a b) p:ℝ)})]
  exact ENNReal.ofReal_le_ofReal (hE n)

private theorem original_annealed_invalid_small {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) :
    SmallEvent (fun n=>annealed n Γ β) (fun n=>{p : History n | ¬valid β 0 p.count p.tape}) := by
  have hz (n : ℕ) : annealed n Γ β {p | ¬valid β 0 p.count p.tape}=0 := by
    let _ := annealed_prob hg hb.le n
    have hE : MeasurableSet {p : History n | ¬valid β 0 p.count p.tape} :=
      (original_valid_tapes_meas (n:=n) β).compl
    have h := annealed_real_of_event hg hb hE
    have hgib (g : Sample n) : gibbsLoops (energy g) Γ β {p | ¬valid β 0 p.count p.tape}=0 :=
      ae_iff.mp (original_valid_tapes_ae (energy g) Γ β)
    simp only [hgib,measureReal_def,ENNReal.toReal_zero,integral_zero] at h
    exact ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right (measure_ne_top _ _)
  simpa only [SmallEvent,hz] using (tendsto_const_nhds (x:=(0:ℝ≥0∞)) (f:=atTop (α:=ℕ)))

private theorem original_smallEvent_union {P : ∀ n,Measure (History n)} {E F : ∀ n,Set (History n)}
    (hE : SmallEvent P E) (hF : SmallEvent P F) : SmallEvent P (fun n=>E n∪F n) := by
  have h : Tendsto (fun n=>P n (E n)+P n (F n)) atTop (𝓝 (0+0)) :=
    (show Tendsto (fun n=>P n (E n)) atTop (𝓝 0) from hE).add hF
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _=>bot_le)
    (fun _=>measure_union_le _ _)

/-- The physical lag topology is genuinely uniform on the two-clock square.
It is not merely convergence on a countable set or Hilbert--Schmidt
convergence. The finite compactness cover is used only after the genuine
unmarked fixed-lag identification; actual Gibbs jump counts control all
off-grid pins simultaneously. -/
theorem fixed_lag_original_physical_uniform {Γ β : ℝ} {hg : 0≤Γ} {hb : 0<β}
    {c : ℝ→ℝ} (h : FixedLag hg hb c) {ε : ℝ} (hε : 0<ε) :
    SmallEvent (fun n=>annealed n Γ β) (fun n=>{p : History n |
      ∃ s∈Icc (0:ℝ) β,∃ t∈Icc (0:ℝ) β, ε< |Q p s t-c (|s-t|)|}) := by
  let I := Icc (0:ℝ) β
  obtain ⟨α,hα,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (fixed_normal h).cont) (ε/3) (by positivity)
  let r := ε/16
  have hr : 0<r := by positivity
  let D := Γ*(Real.exp 2-1)
  have hD : 0≤D := mul_nonneg hg (sub_nonneg.mpr (by
    rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)))
  let δ := min (α/3) (r/(10*(D+1)))
  have hδ : 0<δ := lt_min (by positivity) (div_pos hr (by positivity))
  obtain ⟨S,hS⟩ := (isCompact_Icc : IsCompact I).elim_finite_subcover
    (fun x : I=>Metric.ball (x:ℝ) δ) (fun _=>Metric.isOpen_ball) (by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z,hz⟩,Metric.mem_ball_self hδ⟩)
  let a (x : I) := max 0 ((x:ℝ)-δ)
  let b (x : I) := min β ((x:ℝ)+δ)
  have hx (x : I) : (x:ℝ)∈Icc (a x) (b x) := by
    exact ⟨max_le x.property.1 (by linarith),le_min x.property.2 (by linarith)⟩
  have hw (x : I) : Γ*(b x-a x)*(Real.exp 2-1)≤r/2 := by
    have hlen : b x-a x≤2*δ := by
      have ha := le_max_right (0:ℝ) ((x:ℝ)-δ)
      have hb := min_le_right β ((x:ℝ)+δ)
      linarith only [ha,hb]
    have hδr : δ*(10*(D+1))≤r :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    calc
      Γ*(b x-a x)*(Real.exp 2-1) = D*(b x-a x) := by dsimp [D]; ring
      _ ≤ D*(2*δ) := mul_le_mul_of_nonneg_left hlen hD
      _ ≤ r/2 := by nlinarith only [hδr,hδ,mul_nonneg hD hδ.le]
  let W (x : I) (n : ℕ) := {p : History n | (n:ℝ)*r<(Jumps (Ioc (a x) (b x)) p:ℝ)}
  have hW : SmallEvent (fun n=>annealed n Γ β) (fun n=>⋃ x∈S,W x n) := by
    apply small_menu S
    intro x
    exact original_annealed_short_window hg hb (le_max_left _ _) ((hx x).1.trans (hx x).2)
      (min_le_left _ _) hr (hw x)
  let A (z : I×I) (n : ℕ) := {p : History n | ε/3< |Q p z.1 z.2-c (|(z.1:ℝ)-(z.2:ℝ)|)|}
  have hA : SmallEvent (fun n=>annealed n Γ β) (fun n=>⋃ z∈S.product S,A z n) := by
    apply small_menu (S.product S)
    intro z
    exact fixed_lag_original_pin_near h z.1.property z.2.property _ (by positivity)
  apply small_mono (original_smallEvent_union (original_smallEvent_union hW hA)
    (original_annealed_invalid_small hg hb))
  intro n p hp
  by_contra he
  have hValid : valid β 0 p.count p.tape := by
    by_contra hv
    exact he (Or.inr hv)
  obtain ⟨s,hs,t,ht,hBad⟩ := hp
  obtain ⟨x,hxS,hxs⟩ := mem_iUnion₂.mp (hS hs)
  obtain ⟨y,hyS,hyt⟩ := mem_iUnion₂.mp (hS ht)
  have hBall {w : ℝ} (hwI : w∈I) {z : I} (hz : w∈Metric.ball (z:ℝ) δ) :
      w∈Icc (a z) (b z) := by
    have hh := abs_lt.mp (by simpa only [Metric.mem_ball,Real.dist_eq] using hz)
    exact ⟨max_le hwI.1 (by linarith [hh.1]),le_min hwI.2 (by linarith [hh.2])⟩
  have hCount (z : I) (hz : z∈S) : (Jumps (Ioc (a z) (b z)) p:ℝ)≤(n:ℝ)*r := by
    by_contra! hJ
    exact he (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨z,hz,hJ⟩)))
  have hMove := original_pin_pair_le (hBall hs hxs) (hx x) (hBall ht hyt) (hx y) p p hValid hValid
  have hEach (z : I) (hz : z∈S) : 2*(Jumps (Ioc (a z) (b z)) p:ℝ)/n≤2*r := by
    rcases eq_or_ne n 0 with hn|hn
    · simp only [hn,Nat.cast_zero,div_zero]; positivity
    · have hn' : (0:ℝ)<n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      exact (div_le_iff₀ hn').mpr (by nlinarith only [hCount z hz])
  have hM : |Q p s t-Q p x y|≤4*r := by
    change |overlap (spinPath p s) (spinPath p t)-overlap (spinPath p x) (spinPath p y)|≤_
    exact hMove.trans ((add_le_add (hEach x hxS) (hEach y hyS)).trans_eq (by ring))
  have hGrid : |Q p x y-c (|(x:ℝ)-(y:ℝ)|)|≤ε/3 := by
    by_contra! hG
    exact he (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hxS,hyS⟩,hG⟩)))
  have hΔ : dist (|s-t|) (|(x:ℝ)-(y:ℝ)|) < α := by
    have hx' : |s-(x:ℝ)|<δ := by simpa only [Metric.mem_ball,Real.dist_eq] using hxs
    have hy' : |t-(y:ℝ)|<δ := by simpa only [Metric.mem_ball,Real.dist_eq] using hyt
    rw [Real.dist_eq]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans_lt ?_
    rw [show s-t-((x:ℝ)-(y:ℝ))=(s-(x:ℝ))-(t-(y:ℝ)) by ring]
    exact (abs_sub _ _).trans_lt (by linarith [min_le_left (α/3) (r/(10*(D+1)))])
  have hC : |c (|(x:ℝ)-(y:ℝ)|)-c (|s-t|)|<ε/3 := by
    rw [abs_sub_comm,←Real.dist_eq]
    exact hu _ (time_gap hs ht) _ (time_gap x.property y.property) hΔ
  have hTotal := (abs_sub_le (Q p s t) (Q p x y) (c (|s-t|))).trans
    (add_le_add hM ((abs_sub_le (Q p x y) (c (|(x:ℝ)-(y:ℝ)|)) (c (|s-t|))).trans
      (add_le_add hGrid hC.le)))
  dsimp only [r] at hTotal
  linarith

end SK

#print axioms SK.fixed_lag_original_pin_mean_square
#print axioms SK.fixed_lag_original_pin_near
#print axioms SK.original_annealed_short_window
#print axioms SK.fixed_lag_original_physical_uniform
