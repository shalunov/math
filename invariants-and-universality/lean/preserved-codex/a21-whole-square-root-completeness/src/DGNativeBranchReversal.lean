import DGNativeFiniteError
namespace ToralAbC.Nested.Descent.Shift.Paired.Native
open Symbolic Branch Decoration
open Nested.DualGauge Nested.Variable
open Filter MeasureTheory Set Topology
open scoped Classical ENNReal
noncomputable section
local instance : MeasurableSpace Letter := borel Letter
local instance : BorelSpace Letter := ⟨rfl⟩
variable (T : Trees) (e : Tolerances)

theorem predictor_limit_error {η : ProbabilityMeasure Paired.TapePair} {φ : Nat → Nat}
    (hφ : StrictMono φ) (j k : ∀ N, Row T N)
    (hlim : Tendsto (reflectedLevels T e j k ∘ φ) atTop (𝓝 η))
    (m : Nat) (hbirth : Variable.rank T m+1 ≤ Variable.rank T (m+1))
    (g : Branch.Vector) (hp : parity g=1)
    (hshow : ∀ᶠ l in atTop, present T l (Variable.rank T m) g)
    (hmove : ∀ᶠ N : Nat in atTop, ∃ hN : Variable.rank T m+1 ≤ Variable.rank T N,
      π T hN (k N) = move T hN g (π T hN (j N))) :
    ∃ n : Nat, ∃ ht : Variable.rank T m+1 ≤ Variable.rank T (n+2),
      (η : Measure Paired.TapePair) {p | reflectOriginPredictor T e ht g p.1 ≠ p.2 0}
        ≤ ENNReal.ofReal (4*(1/2:ℝ)^m) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hshow
  let n := max m M
  have hlo : m+1≤n+2 := by have hh := le_max_left m M; omega
  let d := n+2-(m+1)
  have hH : n+2=m+1+d := by dsimp [d]; omega
  let ht := hbirth.trans (rank_mono T hlo)
  refine ⟨n,ht,?_⟩
  let S := finitePredictOk T e n (Variable.rank T m+1) ht g
  have hcl : IsClosed S := finitePredictOk_closed T e n _ ht g
  have hAdeq : {p : Paired.TapePair | reflectOriginPredictor T e ht g p.1 ≠ p.2 0} ⊆ Sᶜ := by
    intro p hp hS
    exact hp (finitePredictOk_correct T e n _ ht g p hS)
  apply (measure_mono hAdeq).trans
  let _ : HasOuterApproxClosed Paired.TapePair := by
    change HasOuterApproxClosed (Tape Letter × Tape Letter)
    infer_instance
  change (η : Measure Paired.TapePair) Sᶜ ≤ ENNReal.ofReal (4*(1/2:ℝ)^m)
  have hb : 0 ≤ 4*(1/2:ℝ)^m := by positivity
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hcl.isOpen_compl).trans
  apply liminf_le_of_le (by isBoundedDefault)
  intro a ha
  have hE : ∀ᶠ i : Nat in atTop,
      ((reflectedLevels T e j k (φ i) : Measure Paired.TapePair) Sᶜ).toReal ≤ 4*(1/2:ℝ)^m := by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (n+2)),
      hφ.tendsto_atTop.eventually hmove] with i hi hm
    obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le hi
    suffices H : ∀ N : Nat, N=n+2+D →
        (∃ hN : Variable.rank T m+1 ≤ Variable.rank T N,
          π T hN (k N) = move T hN g (π T hN (j N))) →
        ((reflectedLevels T e j k N : Measure Paired.TapePair) Sᶜ).toReal ≤ 4*(1/2:ℝ)^m by
      exact H (φ i) hD hm
    intro N hN hmv
    subst N
    obtain ⟨hProof,hAct⟩ := hmv
    exact finite_reflected_prediction_error T e m n d D hH hbirth g hp
      (fun l hl _ => hM l (by have x := le_max_right m M; omega)) _ _ hAct
  obtain ⟨i,hi,hi'⟩ := (ha.and hE).exists
  exact hi.trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).mpr hi')

theorem exact_origin_from_limit {η : ProbabilityMeasure Paired.TapePair} {φ : Nat → Nat}
    (hφ : StrictMono φ) (j k : ∀ N, Row T N)
    (hlim : Tendsto (reflectedLevels T e j k ∘ φ) atTop (𝓝 η))
    (g : Nat → Branch.Vector) (hp : ∀ t, parity (g t)=1)
    (hshow : ∀ t, ∀ᶠ l in atTop, present T l t (g t))
    (hmove : ∀ t, ∀ᶠ N : Nat in atTop, ∃ hN : t+1 ≤ Variable.rank T N,
      π T hN (k N) = move T hN (g t) (π T hN (j N))) :
    ∃ F : Tape Letter → Letter, Measurable F ∧ (∀ᵐ p ∂(η : Measure Paired.TapePair), F p.1 = p.2 0) := by
  choose m hm hb using cofinal_birth T
  have H (a : Nat) := predictor_limit_error T e hφ j k hlim (m a) (hb a)
    (g (Variable.rank T (m a))) (hp _) (hshow _) (hmove _)
  choose n ht hErr using H
  let f (a : Nat) := reflectOriginPredictor T e (ht a) (g (Variable.rank T (m a)))
  apply approximate_coordinate_graph (η : Measure Paired.TapePair) 0 f
    (fun a => reflectOriginPredictor_measurable T e (ht a) _)
  have hBound : ∀ a : Nat, (η : Measure Paired.TapePair) {p | f a p.1 ≠ p.2 0} ≤
      ENNReal.ofReal (4*(1/2:ℝ)^a) := by
    intro a
    refine (hErr a).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hm a)) (by norm_num)
  refine ne_of_lt ((ENNReal.tsum_le_tsum hBound).trans_lt ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2<1)).mul_left 4)]
  exact ENNReal.ofReal_lt_top
theorem reflectedLaw_swap (w v : List Letter) (hw : 0<w.length) (hv : 0<v.length)
    (he : w.length=v.length) : (reflectedLaw w v hw).map Prod.swap = reflectedLaw v w hv := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map Prod.swap ((w.length:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range w.length,
    Measure.dirac (reflectedCenter w v i)) =
    (v.length:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range v.length, Measure.dirac (reflectedCenter v w i)
  rw [Measure.map_smul _ measurable_swap.aemeasurable,Measure.map_finset_sum measurable_swap.aemeasurable,he]
  simp only [Measure.map_dirac]
  congr 1
  rw [← Finset.sum_range_reflect (fun i : Nat => Measure.dirac (reflectedCenter v w i)) v.length]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have hh := Finset.mem_range.mp hi
  unfold reflectedCenter
  apply Prod.ext
  · change shiftTo (cyclic v) ((w.length:ℤ)-1-i) = shiftTo (cyclic v) ((v.length-1-i:Nat):ℤ)
    exact congrArg _ (by omega)
  · change shiftTo (cyclic w) (i:ℤ) = shiftTo (cyclic w) ((v.length:ℤ)-1-((v.length-1-i:Nat):ℤ))
    exact congrArg _ (by omega)

theorem reflected_levels_swap (j k : ∀ N, Row T N) (n : Nat) :
    (reflectedLevels T e j k n).map Prod.swap = reflectedLevels T e k j n := by
  apply reflectedLaw_swap
  rw [size_twisted,size_twisted]

theorem move_is_involution {n t : Nat} (h : t ≤ Variable.rank T n)
    (g : Branch.Vector) (z : Q T h) : move T h g (move T h g z) = z := by
  rw [← move_add]
  have hg : g+g=0 := by
    ext v
    simp only [Finsupp.add_apply,Finsupp.zero_apply]
    apply ZMod.val_injective 2
    rw [ZMod.val_add]
    change ((g v).val+(g v).val)%2=0
    omega
  rw [hg,move_zero]

theorem branch_origin_both (hb : HasBranch T) :
    ∃ η : ProbabilityMeasure Paired.TapePair,
      MeasurePreserving counterShift (η : Measure Paired.TapePair) (η : Measure Paired.TapePair) ∧
      η.map Prod.fst = Nested.DualGauge.Native.torusProbability T e ∧
      η.map Prod.snd = Nested.DualGauge.Native.torusProbability T e ∧
      ∃ F G : Tape Letter → Letter, Measurable F ∧ Measurable G ∧
        (∀ᵐ p ∂(η : Measure Paired.TapePair), F p.1 = p.2 0) ∧
        (∀ᵐ p ∂(η : Measure Paired.TapePair), G p.2 = p.1 0) := by
  obtain ⟨g,hp,hready,η,φ,hφ,hlim,hs,hm₁,hm₂,_⟩ := reflected_branch_torus_probability T e hb
  let j := positiveSource T
  let k := positiveTarget T g
  have hshow (t : Nat) : ∀ᶠ l in atTop, present T l t (g t) :=
    (hready t).mono fun l h => let ⟨_,hg,_⟩ := h; hg
  have hm (t : Nat) : ∀ᶠ N : Nat in atTop, ∃ hN : t+1 ≤ Variable.rank T N,
      π T hN (k N) = move T hN (g t) (π T hN (j N)) := by
    obtain ⟨a,ha⟩ := eventually_atTop.mp (hready t)
    filter_upwards [eventually_ge_atTop (a+1)] with N hN
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    obtain ⟨hl,_,he⟩ := ha l (by omega)
    exact ⟨hl.trans (inc T l),he⟩
  obtain ⟨F,hFm,hFe⟩ := exact_origin_from_limit T e hφ j k hlim g hp hshow hm
  have hlim' : Tendsto (reflectedLevels T e k j ∘ φ) atTop (𝓝 (η.map Prod.swap)) := by
    apply ((ProbabilityMeasure.continuous_map continuous_swap).continuousAt.tendsto.comp hlim).congr'
    exact Eventually.of_forall fun n => reflected_levels_swap T e j k (φ n)
  have hm' (t : Nat) : ∀ᶠ N : Nat in atTop, ∃ hN : t+1 ≤ Variable.rank T N,
      π T hN (j N) = move T hN (g t) (π T hN (k N)) := by
    filter_upwards [hm t] with N he
    obtain ⟨hr,H⟩ := he
    exact ⟨hr,by rw [H,move_is_involution T]⟩
  obtain ⟨G,hGm,hGe⟩ := exact_origin_from_limit T e hφ k j hlim' g hp hshow hm'
  rw [ProbabilityMeasure.toMeasure_map] at hGe
  have hG : ∀ᵐ p : Paired.TapePair ∂(η : Measure Paired.TapePair), G p.2 = p.1 0 :=
    (ae_map_iff measurable_swap.aemeasurable
      (measurableSet_eq_fun (hGm.comp measurable_fst) ((measurable_pi_apply 0).comp measurable_snd))).mp hGe
  exact ⟨η,hs,hm₁,hm₂,F,G,hFm,hGm,hFe,hG⟩
def counterUndo (p : Paired.TapePair) : Paired.TapePair := (back p.1,step p.2)

theorem counterUndo_measurable : Measurable counterUndo :=
  (back_continuous.measurable.comp measurable_fst).prodMk (step_continuous.measurable.comp measurable_snd)

private theorem counter_inverse : counterUndo ∘ counterShift = id := by
  funext p
  apply Prod.ext <;> funext i
  · change p.1 ((i-1)+1) = p.1 i
    exact congrArg _ (by omega)
  · change p.2 ((i+1)-1) = p.2 i
    exact congrArg _ (by omega)

theorem counterUndo_preserving {η : Measure Paired.TapePair}
    (h : MeasurePreserving counterShift η η) : MeasurePreserving counterUndo η η := by
  refine ⟨counterUndo_measurable,?_⟩
  calc
    _ = Measure.map counterUndo (Measure.map counterShift η) := by rw [h.map_eq]
    _ = _ := by rw [Measure.map_map counterUndo_measurable h.measurable,counter_inverse,Measure.map_id]

def counterTranslate (z : ℤ) (p : Paired.TapePair) : Paired.TapePair :=
  (shiftTo p.1 z,shiftTo p.2 (-z))

private theorem counterShift_iter_translate (n : Nat) (p : Paired.TapePair) :
    counterShift^[n] p = counterTranslate n p := by
  induction n with
  | zero =>
    apply Prod.ext <;> funext i
    · change p.1 i = p.1 (0+i)
      rw [zero_add]
    · change p.2 i = p.2 (-0+i)
      rw [neg_zero,zero_add]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    apply Prod.ext <;> funext i
    · change p.1 ((n:ℤ)+(i+1)) = p.1 (((n+1:Nat):ℤ)+i)
      exact congrArg _ (by omega)
    · change p.2 (-(n:ℤ)+(i-1)) = p.2 (-((n+1:Nat):ℤ)+i)
      exact congrArg _ (by omega)

private theorem counterUndo_iter_translate (n : Nat) (p : Paired.TapePair) :
    counterUndo^[n] p = counterTranslate (-(n:ℤ)) p := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,neg_zero]
    exact counterShift_iter_translate 0 p
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    apply Prod.ext <;> funext i
    · change p.1 (-(n:ℤ)+(i-1)) = p.1 (-((n+1:Nat):ℤ)+i)
      exact congrArg _ (by omega)
    · change p.2 (-(-(n:ℤ))+(i+1)) = p.2 (-(-((n+1:Nat):ℤ))+i)
      exact congrArg _ (by omega)

theorem counterTranslate_preserving {η : Measure Paired.TapePair}
    (h : MeasurePreserving counterShift η η) (z : ℤ) : MeasurePreserving (counterTranslate z) η η := by
  cases z with
  | ofNat n =>
    have he : counterTranslate (n:ℤ) = counterShift^[n] :=
      funext fun p => (counterShift_iter_translate n p).symm
    change MeasurePreserving (counterTranslate (n:ℤ)) η η
    rw [he]
    exact h.iterate n
  | negSucc n =>
    rw [Int.negSucc_eq,← Nat.cast_one,← Nat.cast_add]
    have he : counterTranslate (-(↑(n+1):ℤ)) = counterUndo^[n+1] :=
      funext fun p => (counterUndo_iter_translate (n+1) p).symm
    rw [he]
    exact (counterUndo_preserving h).iterate (n+1)

private theorem shiftTo_measurable (i : ℤ) : Measurable (fun x : Tape Letter => shiftTo x i) :=
  Measurable.of_eval fun j => measurable_pi_apply (i+j)

theorem branch_reversal_torus_itinerary (hb : HasBranch T) :
    Nonempty (Paired.Reversal (Nested.DualGauge.Native.torusItineraryLaw T e)) := by
  obtain ⟨η,hstat,h₁,h₂,F,G,hFm,hGm,hFe,hGe⟩ := branch_origin_both T e hb
  have ha := congrArg ProbabilityMeasure.toMeasure h₁
  have hb' := congrArg ProbabilityMeasure.toMeasure h₂
  rw [ProbabilityMeasure.toMeasure_map] at ha hb'
  apply reversal_of_coordinate_graph (η : Measure Paired.TapePair)
     (Nested.DualGauge.Native.torusItineraryLaw T e) ha hb' hstat
  · intro i
    refine ⟨fun x => F (shiftTo x (-i)), hFm.comp (shiftTo_measurable (-i)),?_⟩
    filter_upwards [(counterTranslate_preserving hstat (-i)).quasiMeasurePreserving.ae hFe] with p hp
    change F (shiftTo p.1 (-i)) = p.2 (-(-i)+0) at hp
    simpa only [neg_neg,add_zero] using hp
  · intro i
    refine ⟨fun x => G (shiftTo x (-i)), hGm.comp (shiftTo_measurable (-i)),?_⟩
    filter_upwards [(counterTranslate_preserving hstat i).quasiMeasurePreserving.ae hGe] with p hp
    change G (shiftTo p.2 (-i)) = p.1 (i+0) at hp
    simpa only [add_zero] using hp
end
end ToralAbC.Nested.Descent.Shift.Paired.Native
