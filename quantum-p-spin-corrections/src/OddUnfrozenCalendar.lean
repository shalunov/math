module

public import UnfrozenGaussianClip
public import Paper3.TurnLaw

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
namespace Paper3.UnfrozenExist
open Paper3.Lap Paper3.Thermo UnfrozenLower

def fullTimes {n : ℕ} (w : Paths n) : Finset ℝ :=
  insert 0 (Finset.univ.biUnion fun i : Fin n =>
    (Finset.range (2*(w i).2.1)).image (w i).2.2)

theorem fullTimes_nonempty {n : ℕ} (w : Paths n) : (fullTimes w).Nonempty :=
  ⟨0,Finset.mem_insert_self _ _⟩

theorem fullTimes_card {n : ℕ} (w : Paths n) : (fullTimes w).card ≤ jumps w + 1 := by
  unfold fullTimes jumps
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  rw [Finset.mul_sum]
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
  exact (Finset.card_image_le).trans_eq (Finset.card_range _)

theorem fullTimes_cover {n : ℕ} (w : Paths n) {t : ℝ} (ht : 0 ≤ t) :
    ∃ s ∈ fullTimes w, 0 ≤ s ∧ s ≤ t ∧ state w s = state w t := by
  let e := (fullTimes w).filter (· ≤ t)
  have h0 : (0:ℝ) ∈ e := Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,ht⟩
  let s := e.max' ⟨0,h0⟩
  have hs : s ∈ e := Finset.max'_mem _ _
  have hst := (Finset.mem_filter.mp hs).2
  refine ⟨s,(Finset.mem_filter.mp hs).1,e.le_max' 0 h0,hst,?_⟩
  funext i
  change value (w i) s = value (w i) t
  have he :
      (∑ j ∈ Finset.range (2*(w i).2.1), if (w i).2.2 j ≤ s then (1:ℕ) else 0) =
      (∑ j ∈ Finset.range (2*(w i).2.1), if (w i).2.2 j ≤ t then (1:ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hm : (w i).2.2 j ∈ fullTimes w :=
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨j,hj,rfl⟩⟩)
    by_cases h : (w i).2.2 j ≤ t
    · have h' : (w i).2.2 j ≤ s := e.le_max' _ (Finset.mem_filter.mpr ⟨hm,h⟩)
      simp [h,h']
    · have h' : ¬ ((w i).2.2 j ≤ s) := fun hs' => h (hs'.trans hst)
      simp [h,h']
  unfold value
  rw [he]

theorem turns_clock {n : ℕ} (s : Spin n) (w : Paths n) (i : Fin n) :
    (turns s w i).2 = (w i).2 := by
  unfold turns
  split <;> rfl

theorem fullTimes_turn {n : ℕ} (s : Spin n) (w : Paths n) :
    fullTimes (turns s w) = fullTimes w := by simp only [fullTimes,turns_clock]

theorem jumps_turn {n : ℕ} (s : Spin n) (w : Paths n) : jumps (turns s w) = jumps w := by
  simp only [jumps,turns_clock]

def pairTimes {n : ℕ} (w v : Paths n) : Finset (ℝ × ℝ) :=
  (fullTimes w).product (fullTimes v)

theorem pairTimes_nonempty {n : ℕ} (w v : Paths n) : (pairTimes w v).Nonempty :=
  (fullTimes_nonempty w).product (fullTimes_nonempty v)

def fullPeak {n : ℕ} (w v : Paths n) : ℝ :=
  (pairTimes w v).sup' (pairTimes_nonempty w v) (fun z => |crossQ w v z|)

theorem fullPeak_range {n : ℕ} (w v : Paths n) : fullPeak w v ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_eq_sup' (pairTimes_nonempty w v) (fun z => |crossQ w v z|)
  change (pairTimes w v).sup' _ _ ∈ _
  rw [hz]
  exact ⟨abs_nonneg _,cross_abs _ _ _⟩

theorem fullPeak_le {n : ℕ} (w v : Paths n) (z : ℝ×ℝ) (hs : 0≤z.1) (ht : 0≤z.2) :
    |crossQ w v z| ≤ fullPeak w v := by
  obtain ⟨s,h₁,_,_,hw⟩ := fullTimes_cover w hs
  obtain ⟨t,h₂,_,_,hv⟩ := fullTimes_cover v ht
  have hj : (s,t) ∈ pairTimes w v := Finset.mem_product.mpr ⟨h₁,h₂⟩
  have he : crossQ w v z = crossQ w v (s,t) := by
    unfold crossQ
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      change pm (state w z.1 i)*pm (state v z.2 i) = pm (state w s i)*pm (state v t i)
      rw [hw,hv]
  rw [he]
  exact Finset.le_sup' (f:=fun z => |crossQ w v z|) hj

theorem cross_turn_sum {n : ℕ} (hn : 0<n) (w v : Paths n) (z : ℝ×ℝ) :
    (∑ s : Spin n, Real.exp ((n:ℝ)*High.rate |crossQ (turns s w) v z|)) ≤
       (2:ℝ)^n*((n:ℝ)+1) := by
  let x : Spin n := fun i => decide (value (w i) z.1 = value (v i) z.2)
  have hh (i : Fin n) : spin x i = pm (value (w i) z.1)*pm (value (v i) z.2) := by
    unfold spin x
    cases value (w i) z.1 <;> cases value (v i) z.2 <;> norm_num [pm]
  refine le_trans ?_ (High.all_weights hn x)
  apply Finset.sum_le_sum
  intro s _
  have hx : crossQ (turns s w) v z = overlap x s := by
    unfold crossQ overlap
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [turned_value,hh];ring
  rw [hx]

theorem fullPeak_exp_le {n : ℕ} (w v : Paths n) (s : Spin n) :
     Real.exp ((n:ℝ)*High.rate (fullPeak (turns s w) v)) ≤
       ∑ z ∈ pairTimes w v, Real.exp ((n:ℝ)*High.rate |crossQ (turns s w) v z|) := by
  obtain ⟨z,hz,he⟩ := Finset.exists_mem_eq_sup' (pairTimes_nonempty (turns s w) v)
    (fun z => |crossQ (turns s w) v z|)
  have hz' : z ∈ pairTimes w v := by simpa only [pairTimes,fullTimes_turn] using hz
  rw [fullPeak,he]
  exact Finset.single_le_sum (f:=fun z => Real.exp ((n:ℝ)*High.rate |crossQ (turns s w) v z|))
    (fun z _ => (Real.exp_pos _).le) hz'

/-- Uniform sign average for actual unrestricted clocks. The overhead is
exactly polynomial after a total-jump cutoff, not a two-flip approximation. -/
theorem fullPeak_sign_average {n : ℕ} (hn : 0<n) (w v : Paths n) :
    (∑ s : Spin n, Real.exp ((n:ℝ)*High.rate (fullPeak (turns s w) v))) / ((2:ℝ)^n) ≤
       ((n:ℝ)+1)*((jumps w:ℝ)+1)*((jumps v:ℝ)+1) := by
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => fullPeak_exp_le w v s)
  rw [Finset.sum_comm] at hs
  have he := Finset.sum_le_sum (s:=pairTimes w v) (fun z _ => cross_turn_sum hn w v z)
  have hcard : ((pairTimes w v).card:ℝ) ≤ ((jumps w:ℝ)+1)*((jumps v:ℝ)+1) := by
    have h : (pairTimes w v).card ≤ (jumps w+1)*(jumps v+1) := by
      unfold pairTimes
      exact (Finset.card_product (s:=fullTimes w) (t:=fullTimes v)).trans_le
        (Nat.mul_le_mul (fullTimes_card w) (fullTimes_card v))
    exact_mod_cast h
  rw [div_le_iff₀ (by positivity)]
  refine hs.trans (he.trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  calc
    _ ≤ (((jumps w:ℝ)+1)*((jumps v:ℝ)+1))*((2:ℝ)^n*((n:ℝ)+1)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

theorem covariance_fullPeak {n p : ℕ} (hn : 0<n) (w v : Paths n) {L : ℝ} (hL : 0≤L) :
    pairCov p L w v ≤ L^2*(fullPeak w v)^p/2 := by
  let r := fullPeak w v
  have hI : Integrable (fun z => crossQ w v z ^ p) (area L) :=
    (cross_power w v p).int _
  have hz : ∀ᵐ z ∂area L, z ∈ Set.Icc (0:ℝ) L ×ˢ Set.Icc (0:ℝ) L := by
    rw [Thermo.area,Thermo.clock,Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hi := integral_mono_ae hI (integrable_const (r^p)) (by
    filter_upwards [hz] with z hz'
    exact (le_abs_self _).trans (by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (fullPeak_le w v z hz'.1.1 hz'.2.1) _))
  have hmass : (area L).real Set.univ = L^2 := by
    rw [Measure.real,Thermo.area,← Set.univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul]
    have he : ((clock L) Set.univ).toReal = L := by
      rw [Thermo.clock,Measure.restrict_apply_univ,← Measure.real,Real.volume_real_Icc_of_le hL,sub_zero]
    rw [he,sq]
  rw [integral_const,hmass,smul_eq_mul] at hi
  rw [pairCov,cross_integral,div_le_iff₀ (by positivity : (0:ℝ)<n)]
  nlinarith [mul_le_mul_of_nonneg_left hi (show 0≤(n:ℝ)/2 by positivity)]

theorem clipped_full_sign_average {n p : ℕ} (hn : 0<n) {L δ : ℝ} (hL : 0<L) (hδ : 0≤δ)
    (w v : Paths n)
    (hguard : ∀ r ∈ Icc (0:ℝ) 1, ∀ k, 0 ≤ k → k ≤ L^2*r^p/2 →
      High.cap L k δ ≤ High.rate r) :
    (∑ s : Spin n, ∫ g : Couplings n p, clipWeight L δ (turns s w) g *
      clipWeight L δ v g ∂disorder n p) / ((2:ℝ)^n) ≤
       ((n:ℝ)+1)*((jumps w:ℝ)+1)*((jumps v:ℝ)+1) := by
  refine le_trans ?_ (fullPeak_sign_average hn w v)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro s _
  let w' := turns s w
  let r := fullPeak w' v
  let u := pairCov p L w' v
  let V := pairVar p L w' v
  have h := clipPair_profile (p:=p) hn hL.le δ w' v
  change _ ≤ if u ≤ 0 then 1 else Real.exp ((n:ℝ)*High.clip V u δ) at h
  refine h.trans ?_
  have hr := fullPeak_range w' v
  split
  · exact Real.one_le_exp (mul_nonneg (by positivity)
      ((div_nonneg (sq_nonneg r) (by norm_num)).trans (High.quadratic hr)))
  next hu =>
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    have hv₀ := cov_bounds p hL.le w'
    have hv₁ := cov_bounds p hL.le v
    have hV₀ : 0≤V := div_nonneg (add_nonneg hv₀.1 hv₁.1) (Nat.cast_nonneg n)
    have hV₁ : V≤L^2 := by
      unfold V pairVar oneActionVar
      rw [div_le_iff₀ (by positivity : (0:ℝ)<n)]
      linarith
    have hupos : 0≤u := (lt_of_not_ge hu).le
    exact (High.clipping hL hV₀ hV₁ hupos hδ).trans
      (hguard _ hr _ hupos (covariance_fullPeak hn w' v hL.le))

#print axioms fullTimes_cover
#print axioms fullPeak_sign_average
#print axioms clipped_full_sign_average

end Paper3.UnfrozenExist
