import IU1075Rows

/-! Restricted subgroup cocycle, with an unchanged countable discrete target.
The skew, displacement, and peak arguments adapt IU1077Skew, IU1077Displacement,
IU1077Equivariance and IU1077Rigidity at 25a08127b880ccd394e519f2bf9a79f6ecb13a41. -/
namespace IU1075.Rows
noncomputable section
open IU1077 Function MeasureTheory Measure Set Filter
open scoped Classical ENNReal
variable {G D K : Type} [Group G] [Group D] [Group K]
  [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]

structure Restricted (i : D →* G) (K : Type) [Group K] [MeasurableSpace K] where
  c : D → Tape G → K
  mc : ∀ d, Measurable (c d)
  law : ∀ d e x, c (d*e) x = c d (row (i e) x) * c e x

variable {i : D →* G} (C : Restricted i K)

def Link (a b : Double G → Tape G) :=
  ∃ J : Double G → K, Measurable J ∧
    ∀ d, ∀ᵐ p ∂pairs (G × ℕ), J (both (i d) p) =
      C.c d (a p) * J p * (C.c d (b p))⁻¹

def fiber (A B : Set (Tape G)) (d : D) (p : Double G) : K ≃ K :=
  (Equiv.mulLeft (C.c d (blend A p))).trans (Equiv.mulRight (C.c d (blend B p))⁻¹)

omit [Countable K] [MeasurableSingletonClass K] in
theorem fiber_apply (A B : Set (Tape G)) (d : D) (p : Double G) (k : K) :
    fiber C A B d p k = C.c d (blend A p) * k * (C.c d (blend B p))⁻¹ := rfl

def move (A B : Set (Tape G)) (d : D) (q : Double G × K) :=
  (both (i d) q.1, fiber C A B d q.1 q.2)

set_option maxHeartbeats 1000000 in
theorem move_mp {A B : Set (Tape G)} (ma : MeasurableSet A) (mb : MeasurableSet B) (d : D) :
    MeasurePreserving (move C A B d) (skewMeasure (G × ℕ) K) (skewMeasure (G × ℕ) K) := by
  have m : Measurable (move C A B d) :=
    ((both_mp (i d)).measurable.comp measurable_fst).prodMk
      ((((C.mc d |>.comp (blend_mp ma).measurable).comp measurable_fst).mul measurable_snd).mul
        ((C.mc d |>.comp (blend_mp mb).measurable).comp measurable_fst).inv)
  refine ⟨m,?_⟩
  apply Measure.ext
  intro S ms
  rw [map_apply m ms,Measure.prod_apply (m ms),Measure.prod_apply ms]
  refine Eq.trans (b := ∫⁻ p : Double G, (count : Measure K)
    (Prod.mk (both (i d) p) ⁻¹' S) ∂pairs (G × ℕ)) ?_ ((both_mp (i d)).lintegral_comp
      (measurable_measure_prodMk_left (ν := count) ms))
  apply lintegral_congr
  intro p
  exact (left_right_count (C.c d (blend A p)) (C.c d (blend B p))).measure_preimage
    (measurable_prodMk_left (x := both (i d) p) ms).nullMeasurableSet

def system {A B : Set (Tape G)} (ma : MeasurableSet A) (mb : MeasurableSet B) :
    Dynamics D (skewMeasure (G × ℕ) K) where
  act := move C A B
  mp := move_mp C ma mb
  one := by
    intro q
    have hc (x : Tape G) : C.c 1 x = 1 := by
      have h := C.law 1 1 x
      rw [one_mul,map_one,row_one] at h
      exact mul_left_cancel (h.symm.trans (mul_one _).symm)
    simp [move,fiber,both,Prod.map,hc]
  mul := by
    intro d e q
    simp only [move,fiber_apply,
      map_mul,both_mul,C.law,blend_row,mul_inv_rev,mul_assoc]

theorem cost {A B : Set (Tape G)} (ma : MeasurableSet A) (mb : MeasurableSet B) (d : D) :
    ‖(system C ma mb).koopman d (start (G × ℕ) K) - start (G × ℕ) K‖^2 ≤
      2 * (pairs (G × ℕ)).real {p | C.c d⁻¹ (blend A p) ≠ C.c d⁻¹ (blend B p)} := by
  let a := C.c d⁻¹ ∘ blend A
  let b := C.c d⁻¹ ∘ blend B
  let U := {p | a p ≠ b p}
  let R := graphOver U (fun _ => (1 : K))
  let T := graphOver U (fun p => (a p)⁻¹ * b p)
  have ha : Measurable a := (C.mc _).comp (blend_mp ma).measurable
  have hb : Measurable b := (C.mc _).comp (blend_mp mb).measurable
  have mu : MeasurableSet U := (measurableSet_eq_fun ha hb).compl
  have mr : MeasurableSet R := graph_measurable mu measurable_const
  have mt : MeasurableSet T := graph_measurable mu (ha.inv.mul hb)
  have hr : skewMeasure (G × ℕ) K R = pairs (G × ℕ) U := graph_measure mu measurable_const
  have ht : skewMeasure (G × ℕ) K T = pairs (G × ℕ) U := graph_measure mu (ha.inv.mul hb)
  have hn : skewMeasure (G × ℕ) K (R ∪ T) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_union_le _ _)
    rw [hr,ht]
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩
  have hsum : (skewMeasure (G × ℕ) K).real (R ∪ T) ≤ 2 * (pairs (G × ℕ)).real U := by
    apply (measureReal_union_le _ _).trans
    rw [two_mul,measureReal_def,measureReal_def,hr,ht]
    exact le_rfl
  let W := system C ma mb
  let v := start (G × ℕ) K
  let w := indicatorConstLp 2 (mr.union mt) hn (1 : ℂ)
  have hw : (⇑w) =ᵐ[skewMeasure (G × ℕ) K] (R ∪ T).indicator (fun _ => (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hl : ‖W.op d v - v‖ ≤ ‖w‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (W.op d v) v,W.op_ae d v,hw,start_ae,
      (W.mp d⁻¹).quasiMeasurePreserving.ae start_ae] with q hq hop hw' h1 h2
    change v q = _ at h1
    change v (W.act d⁻¹ q) = if a q.1 * q.2 * (b q.1)⁻¹ = 1 then (1 : ℂ) else 0 at h2
    rw [hq,Pi.sub_apply,hop,hw',h1,h2,mul_inv_eq_one,← eq_inv_mul_iff_mul_eq]
    by_cases hu : a q.1 = b q.1
    · rw [hu,inv_mul_cancel,sub_self,norm_zero]
      exact norm_nonneg _
    by_cases hq1 : q.2 = 1
    · have hmem : q ∈ R ∪ T := Or.inl ⟨hu,hq1⟩
      rw [indicator_of_mem hmem,ite_eq_left hq1]
      split <;> simp
    by_cases hq2 : q.2 = (a q.1)⁻¹ * b q.1
    · have hmem : q ∈ R ∪ T := Or.inr ⟨hu,hq2⟩
      rw [indicator_of_mem hmem,ite_eq_right hq1,ite_eq_left hq2,sub_zero]
    rw [ite_eq_right hq1,ite_eq_right hq2,sub_self,norm_zero]
    exact norm_nonneg _
  exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans
    ((ind_norm (mr.union mt) hn).le.trans hsum)

theorem peak_transport {A B : Set (Tape G)} (ma : MeasurableSet A) (mb : MeasurableSet B)
    (w : Lp ℂ 2 (skewMeasure (G × ℕ) K)) (h : ∀ d, (system C ma mb).koopman d w = w) (d : D) :
    ∀ᵐ p ∂pairs (G × ℕ), ∀ k : K,
      peak w p k ↔ peak w (both (i d) p) (fiber C A B d p k) := by
  filter_upwards [ae_ae_of_ae_prod ((system C ma mb).fixed_ae w h d)] with p hp
  intro k
  have he : w (both (i d) p,fiber C A B d p k) = w (p,k) := by
    have hh := count_eq_zero_iff.mp (ae_iff.mp hp)
    by_contra ne
    exact (show k ∈ (∅ : Set K) from hh ▸ ne).elim
  unfold peak
  rw [he]

theorem graph_link [Infinite D] (hi : Injective i)
    {A B : Set (Tape G)} (ma : MeasurableSet A) (mb : MeasurableSet B)
    (w : Lp ℂ 2 (skewMeasure (G × ℕ) K)) (hw : ‖start (G × ℕ) K - w‖ < 1/2)
    (h : ∀ d, (system C ma mb).koopman d w = w) :
    Link C (blend A) (blend B) := by
  have inv (d : D) : ∀ᵐ p ∂pairs (G × ℕ),
      p ∈ uniquePeaks w ↔ both (i d) p ∈ uniquePeaks w := by
    filter_upwards [peak_transport C ma mb w h d] with p hp
    exact unique_equiv _ hp
  have hall : ∀ᵐ p ∂pairs (G × ℕ), p ∈ uniquePeaks w :=
    ae_iff.mpr ((ergodic i hi _ (measurable_unique w) inv).resolve_left (peaks_positive w hw))
  let R (p : Double G) (k : K) := p ∈ uniquePeaks w → peak w p k
  have ex (p : Double G) : ∃ k, R p k := by
    by_cases hp : p ∈ uniquePeaks w
    · obtain ⟨k,hk,_⟩ := hp
      exact ⟨k,fun _ => hk⟩
    exact ⟨1,fun h => (hp h).elim⟩
  have mr (k : K) : MeasurableSet {p | R p k} :=
    (measurable_unique w).imp (measurable_peak w k)
  obtain ⟨φ,mφ,hφ⟩ := select_borel R mr ex
  refine ⟨φ,measurable_to_countable' mφ,fun d => ?_⟩
  filter_upwards [hall,inv d,peak_transport C ma mb w h d] with p hp he ht
  have hq := he.mp hp
  exact ExistsUnique.unique hq (hφ _ hq) ((ht _).mp (hφ p hp))

end
end IU1075.Rows
