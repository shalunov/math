module
public import SharpRepairPhysicalAccount
import all SharpRepairPhysicalAccount
public import SharpRepairParametricBorelAccount
import all SharpRepairParametricBorelAccount
public import Mathlib.Probability.Kernel.Disintegration.Unique

public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.SharpRepair

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

private noncomputable def densityRowMass (K : Kernel A B) (d : A × B → ℝ≥0∞) (a : A) :=
  ∫⁻ b, d (a,b) ∂K a

private theorem densityRowMass_measurable (K : Kernel A B) [IsMarkovKernel K]
    {d : A × B → ℝ≥0∞} (hd : Measurable d) :
    Measurable (densityRowMass K d) := hd.lintegral_kernel_prod_right'

private noncomputable def normalizedDensityKernel (K : Kernel A B) [IsMarkovKernel K]
    (d : A × B → ℝ≥0∞) (hd : Measurable d) : Kernel A B where
  toFun a := if densityRowMass K d a = 1 then (K a).withDensity (fun b => d (a,b)) else K a
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    change Measurable (fun a =>
      (if densityRowMass K d a = 1 then (K a).withDensity (fun b => d (a,b)) else K a) s)
    have he (a : A) :
      (if densityRowMass K d a = 1 then (K a).withDensity (fun b => d (a,b)) else K a) s =
      (if densityRowMass K d a = 1 then ∫⁻ b in s, d (a,b) ∂K a else K a s) := by
        split_ifs <;> simp only [withDensity_apply _ hs]
    simp_rw [he]
    apply Measurable.ite (measurableSet_eq_fun (densityRowMass_measurable K hd) measurable_const)
    · have he := (hd.indicator (measurable_snd hs)).lintegral_kernel_prod_right' (κ:=K)
      convert he using 1
      funext a
      exact (lintegral_indicator hs _).symm
    · exact K.measurable_coe hs

private theorem normalizedDensityKernel_markov (K : Kernel A B) [IsMarkovKernel K]
    (d : A × B → ℝ≥0∞) (hd : Measurable d) : IsMarkovKernel (normalizedDensityKernel K d hd) where
  isProbabilityMeasure a := by
    constructor
    change (if densityRowMass K d a = 1 then (K a).withDensity (fun b => d (a,b)) else K a) univ = 1
    split_ifs with h
    · rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      exact h
    · exact measure_univ

private theorem normalizedDensityKernel_ac (K : Kernel A B) [IsMarkovKernel K]
    {d : A × B → ℝ≥0∞} (hd : Measurable d) (a : A) : normalizedDensityKernel K d hd a ≪ K a := by
  change (if densityRowMass K d a = 1 then (K a).withDensity (fun b => d (a,b)) else K a) ≪ K a
  split_ifs
  · exact withDensity_absolutelyContinuous _ _
  · exact Measure.AbsolutelyContinuous.rfl

/-- Conditional domination for Markov disintegrations, obtained by
normalizing the ordinary joint RN derivative on its full base set.
No kernel-RN hypothesis or exceptional uncountable choice is needed. -/
theorem markov_kernel_ac_of_pair (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [StandardBorelSpace B] [Nonempty B] (J K : Kernel A B) [IsMarkovKernel J] [IsMarkovKernel K]
    (h : μ ⊗ₘ J ≪ ν ⊗ₘ K) : ∀ᵐ a ∂μ, J a ≪ K a := by
  have hSelf : μ ⊗ₘ J ≪ μ ⊗ₘ K := Measure.absolutelyContinuous_compProd_of_compProd h
  let d := (μ ⊗ₘ J).rnDeriv (μ ⊗ₘ K)
  have hd : Measurable d := (μ ⊗ₘ J).measurable_rnDeriv _
  have hD : (μ ⊗ₘ K).withDensity d = μ ⊗ₘ J := Measure.withDensity_rnDeriv_eq _ _ hSelf
  let m := densityRowMass K d
  have hm : Measurable m := densityRowMass_measurable K hd
  have hMarg : μ.withDensity m = μ := by
    ext s hs
    rw [withDensity_apply _ hs]
    change (∫⁻ a in s, ∫⁻ b, d (a,b) ∂K a ∂μ) = μ s
    have hSet : (∫⁻ x in s ×ˢ univ, d x ∂(μ ⊗ₘ K)) =
        ∫⁻ a in s, ∫⁻ b, d (a,b) ∂K a ∂μ := by
      simpa only [Measure.restrict_univ] using
        Measure.setLIntegral_compProd (μ:=μ) (κ:=K) hd hs MeasurableSet.univ
    rw [← hSet,← withDensity_apply _ (hs.prod MeasurableSet.univ),hD,
      Measure.compProd_apply_prod hs MeasurableSet.univ]
    simp
  have hFull : m =ᵐ[μ] (1 : A → ℝ≥0∞) := by
    apply (withDensity_eq_iff_of_sigmaFinite hm.aemeasurable measurable_const.aemeasurable).mp
    change μ.withDensity m = μ.withDensity (1 : A → ℝ≥0∞)
    rw [hMarg,withDensity_one]
  let L := normalizedDensityKernel K d hd
  let _ : IsMarkovKernel L := normalizedDensityKernel_markov K d hd
  have hL : μ ⊗ₘ L = μ ⊗ₘ J := by
    rw [← hD]
    ext s hs
    rw [Measure.compProd_apply hs,withDensity_apply _ hs,
      ← lintegral_indicator hs,Measure.lintegral_compProd (hd.indicator hs)]
    apply lintegral_congr_ae
    filter_upwards [hFull] with a ha
    change densityRowMass K d a = 1 at ha
    change (if densityRowMass K d a = 1 then (K a).withDensity (fun b => d (a,b)) else K a)
      (Prod.mk a ⁻¹' s) = _
    rw [ite_eq_left ha,withDensity_apply _ (measurable_prodMk_left hs),
      ← lintegral_indicator (measurable_prodMk_left hs)]
    rfl
  have hJL' : μ ⊗ₘ J = (μ ⊗ₘ J).fst ⊗ₘ L := by
    rw [Measure.fst_compProd]
    exact hL.symm
  have hJL : ∀ᵐ a ∂μ, L a = (μ ⊗ₘ J).condKernel a := by
    simpa only [Measure.fst_compProd] using eq_condKernel_of_measure_eq_compProd L hJL'
  filter_upwards [hJL,condKernel_compProd μ J] with a ha hb
  have he : L a = J a := ha.trans hb
  rw [← he]
  exact normalizedDensityKernel_ac K hd a


private theorem actual_ac_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {P Q : Measure A} (h : P ≪ Q) {f : A → B} (hf : Measurable f) : P.map f ≪ Q.map f := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs h0
  rw [Measure.map_apply hf hs] at h0 ⊢
  exact h h0

section Lag
variable {Z : Type*} [MeasurableSpace Z]

def tracePair (n : ℕ) (i j : Fin (n+1)) (w : TraceHistory Z n) : Z × Z :=
  (traceVertex n i w,traceVertex n j w)

theorem measurable_tracePair (n : ℕ) (i j : Fin (n+1)) :
    Measurable (tracePair (Z:=Z) n i j) :=
  (measurable_traceVertex n i).prodMk (measurable_traceVertex n j)

private def dropMiddle (w : (Z × Z) × Z) : Z × Z := (w.1.1,w.2)

private theorem measurable_dropMiddle : Measurable (dropMiddle (Z:=Z)) :=
  (measurable_fst.comp measurable_fst).prodMk measurable_snd

private theorem trace_advance_pairUpdate
    (J : Kernel Z Z) [IsMarkovKernel J] {n : ℕ}
    (Q : Measure (TraceHistory Z n)) [IsFiniteMeasure Q] {f : TraceHistory Z n → Z}
    (hf : Measurable f) :
    (traceAdvance J n Q).map (fun w => (f w.1,w.2)) =
      ((Q.map (fun w => (f w,traceLast n w))) ⊗ₘ
        J.comap Prod.snd measurable_snd).map dropMiddle := by
  let g : TraceHistory Z (n+1) → Z × Z := fun w => (f w.1,w.2)
  have hg : Measurable g := (hf.comp measurable_fst).prodMk measurable_snd
  change (traceAdvance J n Q).map g = _
  ext A hA
  rw [Measure.map_apply hg hA, Measure.map_apply measurable_dropMiddle hA]
  change (Q ⊗ₘ J.comap (traceLast n) (measurable_traceLast n))
    ((fun w : TraceHistory Z n × Z => (f w.1,w.2)) ⁻¹' A) = _
  have hg' : Measurable (fun w : TraceHistory Z n × Z => (f w.1,w.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  rw [Measure.compProd_apply (hg' hA),
    Measure.compProd_apply (measurable_dropMiddle hA),
    lintegral_map (Kernel.measurable_kernel_prodMk_left (measurable_dropMiddle hA))
      (hf.prodMk (measurable_traceLast n))]
  simp only [Kernel.comap_apply]
  rfl

private theorem stationary_pairUpdate
    (L : Kernel Z Z) [IsMarkovKernel L] (r : Measure Z) [IsFiniteMeasure r] :
    (((r ⊗ₘ L) ⊗ₘ L.comap Prod.snd measurable_snd).map dropMiddle) = r ⊗ₘ (L ∘ₖ L) := by
  ext A hA
  rw [Measure.map_apply measurable_dropMiddle hA,Measure.compProd_apply (measurable_dropMiddle hA),
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (measurable_dropMiddle hA)),
    Measure.compProd_apply hA]
  congr 1
  funext x
  have hx := Kernel.comp_apply' L L x (measurable_prodMk_left (x:=x) hA)
  rw [hx]
  simp only [Kernel.comap_apply]
  rfl

private theorem trace_advance_latest_pair_ac
    (J L : Kernel Z Z) [IsMarkovKernel J] [IsMarkovKernel L] (r : Measure Z)
    [IsFiniteMeasure r] {n : ℕ}
    (Q : Measure (TraceHistory Z n)) [IsFiniteMeasure Q] {f : TraceHistory Z n → Z}
    (hf : Measurable f)
    (hPrev : Q.map (fun w => (f w,traceLast n w)) ≪ r ⊗ₘ L)
    (hNext : ∀ᵐ z ∂Q.map (traceLast n), J z ≪ L z)
    (hLag : ∀ x, (L ∘ₖ L) x ≪ L x) :
    (traceAdvance J n Q).map (fun w => (f w.1,w.2)) ≪ r ⊗ₘ L := by
  let D := Q.map (fun w => (f w,traceLast n w))
  have hD : D.map Prod.snd = Q.map (traceLast n) := by
    change (Q.map (fun w => (f w,traceLast n w))).map Prod.snd = _
    rw [Measure.map_map measurable_snd (hf.prodMk (measurable_traceLast n))]
    rfl
  let J' : Kernel (Z × Z) Z := J.comap Prod.snd measurable_snd
  let L' : Kernel (Z × Z) Z := L.comap Prod.snd measurable_snd
  have hAe : ∀ᵐ p ∂D, J' p ≪ L' p := by
    rw [← hD] at hNext
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hNext] with p hp
    exact hp
  have hRef : D ⊗ₘ J' ≪ (r ⊗ₘ L) ⊗ₘ L' := hPrev.compProd hAe
  have he := actual_ac_map hRef measurable_dropMiddle
  rw [stationary_pairUpdate L r] at he
  rw [trace_advance_pairUpdate J Q hf]
  exact he.trans (Measure.AbsolutelyContinuous.compProd_right (ae_of_all _ hLag))

private theorem traceDiag_controlled (L : Kernel Z Z) [IsMarkovKernel L]
    (r : Measure Z) [IsFiniteMeasure r] (hDiag : ∀ z, Kernel.id z ≪ L z) :
    r.map (fun z => (z,z)) ≪ r ⊗ₘ L := by
  rw [show r.map (fun z => (z,z)) = r ⊗ₘ Kernel.id from ?_]
  · exact Measure.AbsolutelyContinuous.compProd_right (ae_of_all _ hDiag)
  · ext s hs
    have hf : Measurable (fun z : Z => (z,z)) := measurable_id.prodMk measurable_id
    rw [Measure.map_apply hf hs,Measure.compProd_apply hs]
    simp_rw [Kernel.id_apply,Measure.dirac_apply' _ (measurable_prodMk_left hs)]
    exact (lintegral_indicator_one ((measurable_id.prodMk measurable_id) hs)).symm

private theorem trace_advance_all_pairs_ac
    (J L : Kernel Z Z) [IsMarkovKernel J] [IsMarkovKernel L] (r : Measure Z)
    [IsFiniteMeasure r] {n : ℕ}
    (Q : Measure (TraceHistory Z n)) [IsFiniteMeasure Q]
    (hPrev : ∀ i j, Q.map (tracePair n i j) ≪ r ⊗ₘ L)
    (hNext : ∀ᵐ z ∂Q.map (traceLast n), J z ≪ L z)
    (hLag : ∀ x, (L ∘ₖ L) x ≪ L x)
    (hDiag : ∀ z, Kernel.id z ≪ L z)
    (hSym : (r ⊗ₘ L).map Prod.swap = r ⊗ₘ L) (hStat : L ∘ₘ r = r) :
    ∀ i j, (traceAdvance J n Q).map (tracePair (n+1) i j) ≪ r ⊗ₘ L := by
  let Q' := traceAdvance J n Q
  have hLatest (i : Fin (n+1)) :
      Q'.map (tracePair (n+1) i.castSucc (Fin.last (n+1))) ≪ r ⊗ₘ L := by
    let f := traceVertex (Z:=Z) n i
    have hP : Q.map (fun w => (f w,traceLast n w)) ≪ r ⊗ₘ L := by
      change Q.map (fun w => (traceVertex n i w,traceLast n w)) ≪ _
      have hh : (fun w : TraceHistory Z n => (traceVertex n i w,traceLast n w)) = tracePair n i (Fin.last n) :=
        funext (fun w => congrArg (Prod.mk (traceVertex n i w)) (traceVertex_last n w).symm)
      rw [hh]
      exact hPrev _ _
    have hA := trace_advance_latest_pair_ac J L r Q (measurable_traceVertex n i) hP hNext hLag
    unfold tracePair
    rw [traceVertex_succCast,traceVertex_succLast]
    exact hA
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      let v := traceVertex (Z:=Z) (n+1) (Fin.last (n+1))
      have hm := actual_ac_map (hLatest (Fin.last n)) measurable_snd
      change ((Q'.map (tracePair (n+1) (Fin.last n).castSucc (Fin.last (n+1)))).map Prod.snd)
        ≪ (r ⊗ₘ L).snd at hm
      rw [Measure.snd_compProd,hStat,
        Measure.map_map measurable_snd (measurable_tracePair (n+1) _ _)] at hm
      change Q'.map v ≪ r at hm
      have hd : Measurable (fun z : Z => (z,z)) := measurable_id.prodMk measurable_id
      change Q'.map ((fun z : Z => (z,z)) ∘ v) ≪ _
      rw [← Measure.map_map hd (measurable_traceVertex _ _)]
      exact (actual_ac_map hm hd).trans (traceDiag_controlled L r hDiag)
    | cast j =>
      have he := actual_ac_map (hLatest j) measurable_swap
      rw [hSym,Measure.map_map measurable_swap (measurable_tracePair (n+1) _ _)] at he
      exact he
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact hLatest i
    | cast j =>
      unfold tracePair
      rw [traceVertex_succCast,traceVertex_succCast]
      let F : TraceHistory Z (n+1) → TraceHistory Z n := Prod.fst
      change Q'.map (tracePair n i j ∘ F) ≪ _
      have hf : Measurable F := measurable_fst
      rw [← Measure.map_map (measurable_tracePair n i j) hf]
      rw [show Q'.map F = Q from traceAdvance_project J n Q]
      exact hPrev i j

/-- Every cross-pair of actual pre-shortening stopped histories lies
in the fixed reversible control band. This includes nonadjacent slots,
which is precisely what is needed to retain newly inserted shortcuts. -/
theorem directed_exits_all_pairs_controlled [StandardBorelSpace Z] [Nonempty Z]
    (γ : Measure (Z × Z)) [IsFiniteMeasure γ] (r : Measure Z) [IsFiniteMeasure r]
    (L : Kernel Z Z) [IsMarkovKernel L] (hγ : γ ≪ r ⊗ₘ L)
    (hLag : ∀ z, (L ∘ₖ L) z ≪ L z) (hDiag : ∀ z, Kernel.id z ≪ L z)
    (hSym : (r ⊗ₘ L).map Prod.swap = r ⊗ₘ L) (hStat : L ∘ₘ r = r)
    (n : ℕ) (i j : Fin (n+2)) :
    let J := γ.condKernel
    let h := directedAcceptance γ
    let a := γ.fst - directedCommon γ
    (traceExit J h a n).map (tracePair (n+1) i j) ≪ r ⊗ₘ L := by
  intro J h a
  let _ : IsFiniteMeasure a := isFiniteMeasure_of_le _ (Measure.sub_le (μ:=γ.fst) (ν:=directedCommon γ))
  have hκ : γ.fst ⊗ₘ J ≪ r ⊗ₘ L := by rwa [γ.disintegrate J]
  have hg : γ.fst ≪ r := by
    have hF := actual_ac_map hγ measurable_fst
    change γ.fst ≪ (r ⊗ₘ L).fst at hF
    rwa [Measure.fst_compProd] at hF
  have hKernel : ∀ᵐ z ∂γ.fst, J z ≪ L z := markov_kernel_ac_of_pair γ.fst r J L hκ
  have hLast (k : ℕ) : (traceLive J h a k).map (traceLast k) ≤ γ.fst := by
    rw [traceLive_last J h (directedAcceptance_measurable γ) (directedAcceptance_le_one γ) a k]
    exact (Measure.le_sum (arrivalsIter J h a) k).trans (directed_visits_occupation γ).1
  have hNxt (k : ℕ) : ∀ᵐ z ∂(traceLive J h a k).map (traceLast k), J z ≪ L z :=
    ae_mono (hLast k) hKernel
  have hFin (k : ℕ) : IsFiniteMeasure (traceLive J h a k) :=
    traceLive_finite J h (directedAcceptance_le_one γ) a k
  have hLive (k : ℕ) (b c : Fin (k+1)) :
      (traceLive J h a k).map (tracePair k b c) ≪ r ⊗ₘ L := by
    induction k with
    | zero =>
      have ha : a ≪ r := (Measure.absolutelyContinuous_of_le (Measure.sub_le (μ:=γ.fst)
        (ν:=directedCommon γ))).trans hg
      change a.map (fun z => (z,z)) ≪ _
      exact (actual_ac_map ha (measurable_id.prodMk measurable_id)).trans
        (traceDiag_controlled L r hDiag)
    | succ k ih =>
      let _ := hFin k
      have he := trace_advance_all_pairs_ac J L r (traceLive J h a k) ih (hNxt k) hLag hDiag hSym hStat b c
      have hR : traceLive J h a (k+1) ≪ traceAdvance J k (traceLive J h a k) :=
        withDensity_absolutelyContinuous _ _
      exact (actual_ac_map hR (measurable_tracePair (k+1) b c)).trans he
  let _ := hFin n
  have he := trace_advance_all_pairs_ac J L r (traceLive J h a n) (hLive n) (hNxt n) hLag hDiag hSym hStat i j
  have hR : traceExit J h a n ≪ traceAdvance J n (traceLive J h a n) :=
    withDensity_absolutelyContinuous _ _
  exact (actual_ac_map hR (measurable_tracePair (n+1) i j)).trans he

end Lag


section PhysicalCarrier
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]

def controlledForwardRead (z : TaggedNode X Y × TaggedNode X Y) : X × Y :=
  (leftRead z.1,rightRead z.2)

omit [StandardBorelSpace X] [StandardBorelSpace Y] in
theorem measurable_controlledForwardRead : Measurable (controlledForwardRead (X:=X) (Y:=Y)) :=
  (measurable_leftRead.comp measurable_fst).prodMk (measurable_rightRead.comp measurable_snd)

private theorem forwardTag_embedding (x₀ : X) (y₀ : Y) : MeasurableEmbedding (forwardTag x₀ y₀) :=
  (measurable_forwardTag x₀ y₀).measurableEmbedding
    (fun _ _ h => congrArg controlledForwardRead h)

private theorem reverseTag_embedding (x₀ : X) (y₀ : Y) : MeasurableEmbedding (reverseTag x₀ y₀) :=
  (measurable_reverseTag x₀ y₀).measurableEmbedding
    (fun _ _ h => congrArg (fun q => (leftRead q.2,rightRead q.1)) h)

noncomputable def physicalForwardControl (x₀ : X) (y₀ : Y)
    (C : Measure (TaggedNode X Y × TaggedNode X Y)) : Measure (X × Y) :=
  (C.restrict (range (forwardTag x₀ y₀))).map controlledForwardRead

theorem forward_control_back_to_tags (x₀ : X) (y₀ : Y)
    (C : Measure (TaggedNode X Y × TaggedNode X Y)) :
    (physicalForwardControl x₀ y₀ C).map (forwardTag x₀ y₀) =
      C.restrict (range (forwardTag x₀ y₀)) := by
  rw [physicalForwardControl,Measure.map_map (measurable_forwardTag x₀ y₀) measurable_controlledForwardRead]
  have he : C.restrict (range (forwardTag x₀ y₀)) =
      (C.restrict (range (forwardTag x₀ y₀))).map id := Measure.map_id.symm
  exact (Measure.map_congr (by
    filter_upwards [ae_restrict_mem (forwardTag_embedding x₀ y₀).measurableSet_range] with z hz
    obtain ⟨p,rfl⟩ := hz
    rfl : (forwardTag x₀ y₀ ∘ controlledForwardRead) =ᵐ[C.restrict (range (forwardTag x₀ y₀))] id)).trans he.symm

theorem physical_control_iff_tagged_control (x₀ : X) (y₀ : Y)
    (C : Measure (TaggedNode X Y × TaggedNode X Y)) (P : Measure (X × Y)) :
    P ≪ physicalForwardControl x₀ y₀ C ↔ P.map (forwardTag x₀ y₀) ≪ C := by
  constructor
  · intro h
    have he := actual_ac_map h (measurable_forwardTag x₀ y₀)
    rw [forward_control_back_to_tags] at he
    exact he.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  · intro h
    have hc : ∀ᵐ q ∂P.map (forwardTag x₀ y₀), q ∈ range (forwardTag x₀ y₀) :=
      ae_map_mem_range (forwardTag_embedding x₀ y₀).measurableSet_range
        (measurable_forwardTag x₀ y₀).aemeasurable
    have hh := h.restrict (range (forwardTag x₀ y₀))
    rw [Measure.restrict_eq_self_of_ae_mem hc] at hh
    have he := actual_ac_map hh (measurable_controlledForwardRead (X:=X) (Y:=Y))
    rw [Measure.map_map measurable_controlledForwardRead (measurable_forwardTag x₀ y₀)] at he
    change P.map id ≪ physicalForwardControl x₀ y₀ C at he
    rwa [Measure.map_id] at he

theorem tagged_directed_flow_control (x₀ : X) (y₀ : Y)
    (C : Measure (TaggedNode X Y × TaggedNode X Y)) (hSym : C.map Prod.swap = C)
    (σ π : Measure (X × Y)) (hσ : σ ≪ physicalForwardControl x₀ y₀ C)
    (hπ : π ≪ physicalForwardControl x₀ y₀ C) :
    directedBipartiteFlow x₀ y₀ σ π ≪ C := by
  unfold directedBipartiteFlow
  apply Measure.AbsolutelyContinuous.add_left_iff.2
  refine ⟨(physical_control_iff_tagged_control x₀ y₀ C σ).1 hσ,?_⟩
  have hp := actual_ac_map ((physical_control_iff_tagged_control x₀ y₀ C π).1 hπ)
    (measurable_swap (α:=TaggedNode X Y) (β:=TaggedNode X Y))
  rw [hSym,Measure.map_map measurable_swap (measurable_forwardTag x₀ y₀)] at hp
  exact hp

private def actualTaggedEdgeRange (x₀ : X) (y₀ : Y) :
    Set (TaggedNode X Y × TaggedNode X Y) :=
  range (forwardTag x₀ y₀) ∪ range (reverseTag x₀ y₀)

private theorem taggedDirected_actualRange (x₀ : X) (y₀ : Y) (σ π : Measure (X × Y)) :
    ∀ᵐ z ∂directedBipartiteFlow x₀ y₀ σ π, z ∈ actualTaggedEdgeRange x₀ y₀ := by
  rw [directedBipartiteFlow,ae_add_measure_iff]
  exact ⟨(ae_map_mem_range (forwardTag_embedding x₀ y₀).measurableSet_range
    (measurable_forwardTag x₀ y₀).aemeasurable).mono (fun _ h => Or.inl h),
    (ae_map_mem_range (reverseTag_embedding x₀ y₀).measurableSet_range
    (measurable_reverseTag x₀ y₀).aemeasurable).mono (fun _ h => Or.inr h)⟩

private theorem traceSupported_mono_local {Z : Type*} {S T : Set (Z × Z)} (h : S ⊆ T)
    (n : ℕ) (w : TraceHistory Z n) (hw : traceSupported S n w) : traceSupported T n w := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih w.1 hw.1,h hw.2⟩

omit [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y] in
private theorem actualTagged_pair_forward (x₀ : X) (y₀ : Y) (n : ℕ)
    (w : TraceHistory (TaggedNode X Y) (2*n+1))
    (h : traceSupported (actualTaggedEdgeRange x₀ y₀) (2*n+1) w)
    (hFirst : (traceFirst (2*n+1) w).1 = false) (i j : Fin (n+1)) :
    tracePair (2*n+1) (xAddress n i) (yAddress n j) w ∈ range (forwardTag x₀ y₀) := by
  have hT : traceSupported {z | taggedEdge (fun _ _ => True) z} (2*n+1) w := by
    apply traceSupported_mono_local ?_ _ _ h
    rintro _ (hEdge|hEdge)
    · obtain ⟨p,rfl⟩ := hEdge
      exact Or.inl ⟨rfl,rfl,trivial⟩
    · obtain ⟨p,rfl⟩ := hEdge
      exact Or.inr ⟨rfl,rfl,trivial⟩
  have hParity := traceTagged_parity (fun _ _ => True) _ w hT hFirst
  have hForward (s : Fin (n+1)) :
      tracePair (2*n+1) (xAddress n s) (yAddress n s) w ∈ range (forwardTag x₀ y₀) := by
    let t : Fin (2*n+1) := ⟨2*s.val,by omega⟩
    have he := traceSupported_adjacency _ w h t
    have he₁ : t.castSucc = xAddress n s := Fin.ext rfl
    have he₂ : t.succ = yAddress n s := Fin.ext rfl
    change tracePair (2*n+1) t.castSucc t.succ w ∈ _ at he
    rw [he₁,he₂] at he
    rcases he with he|he
    · exact he
    · obtain ⟨p,hp⟩ := he
      have hFalse : (traceVertex (2*n+1) (xAddress n s) w).1 = false := by
        simpa [xAddress] using hParity (xAddress n s)
      have hx := congrArg (fun z : TaggedNode X Y × TaggedNode X Y => z.1.1) hp
      change true = (traceVertex (2*n+1) (xAddress n s) w).1 at hx
      rw [hFalse] at hx
      contradiction
  obtain ⟨p,hp⟩ := hForward i
  obtain ⟨q,hq⟩ := hForward j
  have h1 := congrArg Prod.fst hp
  have h2 := congrArg Prod.snd hq
  exact ⟨(p.1,q.2),Prod.ext h1 h2⟩

theorem controlled_readTaggedWord_all_pairs [Nonempty X] [Nonempty Y]
    (x₀ : X) (y₀ : Y) (σ π : Measure (X × Y)) [IsFiniteMeasure σ] [IsFiniteMeasure π]
    (r : Measure (TaggedNode X Y)) [IsFiniteMeasure r]
    (L : Kernel (TaggedNode X Y) (TaggedNode X Y)) [IsMarkovKernel L]
    (hγ : directedBipartiteFlow x₀ y₀ σ π ≪ r ⊗ₘ L)
    (hLag : ∀ z, (L ∘ₖ L) z ≪ L z) (hDiag : ∀ z, Kernel.id z ≪ L z)
    (hSym : (r ⊗ₘ L).map Prod.swap = r ⊗ₘ L) (hStat : L ∘ₘ r = r)
    (n : ℕ) (η : Measure (TraceHistory (TaggedNode X Y) (2*n+1)))
    (hη : let γ := directedBipartiteFlow x₀ y₀ σ π
      η ≤ traceExit γ.condKernel (directedAcceptance γ) (γ.fst-directedCommon γ) (2*n))
    (hFirst : ∀ᵐ w ∂η, (traceFirst (2*n+1) w).1 = false) (i j : Fin (n+1)) :
    ((η.map (readTaggedWord n)).map (fun w => (w.1 i,w.2 j))) ≪
      physicalForwardControl x₀ y₀ (r ⊗ₘ L) := by
  let γ := directedBipartiteFlow x₀ y₀ σ π
  let f := tracePair (Z:=TaggedNode X Y) (2*n+1) (xAddress n i) (yAddress n j)
  have hf : Measurable f := measurable_tracePair _ _ _
  have hηAC := Measure.absolutelyContinuous_of_le hη
  have hAC : η.map f ≪ r ⊗ₘ L := (actual_ac_map hηAC hf).trans
    (directed_exits_all_pairs_controlled γ r L hγ hLag hDiag hSym hStat (2*n) (xAddress n i) (yAddress n j))
  have hSource : ∀ᵐ w ∂η, traceSupported (actualTaggedEdgeRange x₀ y₀) (2*n+1) w :=
    hηAC.ae_le (directed_exiting_histories_supported γ (taggedDirected_actualRange x₀ y₀ σ π) (2*n))
  have hF : ∀ᵐ w ∂η, f w ∈ range (forwardTag x₀ y₀) := by
    filter_upwards [hSource,hFirst] with w hw hw'
    exact actualTagged_pair_forward x₀ y₀ n w hw hw' i j
  have hFR : ∀ᵐ q ∂η.map f, q ∈ range (forwardTag x₀ y₀) :=
    (ae_map_iff hf.aemeasurable (forwardTag_embedding x₀ y₀).measurableSet_range).mpr hF
  have hAbs := hAC.restrict (range (forwardTag x₀ y₀))
  rw [Measure.restrict_eq_self_of_ae_mem hFR] at hAbs
  have hFinal := actual_ac_map hAbs (measurable_controlledForwardRead (X:=X) (Y:=Y))
  rw [Measure.map_map measurable_controlledForwardRead hf] at hFinal
  have hm : Measurable (fun w : (Fin (n+1) → X) × (Fin (n+1) → Y) => (w.1 i,w.2 j)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
  rw [Measure.map_map hm (measurable_readTaggedWord n)]
  exact hFinal

end PhysicalCarrier


section MovingPhysicalControl
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]
/-- The parametric raw account can keep the entire cross-position law
in one fixed physical band, before any chosen Borel shortening. -/
theorem physical_parametric_raw_controlled_path_account
    (R : Set (A × (X × Y))) (hR : MeasurableSet R)
    (x₀ : X) (y₀ : Y) (σ π : Kernel A (X × Y)) [IsFiniteKernel σ] [IsFiniteKernel π]
    (α : Kernel A X) (β : Kernel A Y)
    (hσX : ∀ a, (σ a).fst ≤ α a) (hσY : ∀ a, (σ a).snd ≤ β a)
    (hπX : ∀ a, (π a).fst ≤ α a) (hπY : ∀ a, (π a).snd ≤ β a)
    (hσ : ∀ a, ∀ᵐ z ∂σ a, (a,z) ∈ R) (hπ : ∀ a, ∀ᵐ z ∂π a, (a,z) ∈ R)
    (r : Measure (TaggedNode X Y)) [IsFiniteMeasure r]
    (L₀ : Kernel (TaggedNode X Y) (TaggedNode X Y)) [IsMarkovKernel L₀]
    (hLag : ∀ z, (L₀ ∘ₖ L₀) z ≪ L₀ z) (hDiag : ∀ z, Kernel.id z ≪ L₀ z)
    (hSym : (r ⊗ₘ L₀).map Prod.swap = r ⊗ₘ L₀) (hStat : L₀ ∘ₘ r = r)
    (hσBand : ∀ a, σ a ≪ physicalForwardControl x₀ y₀ (r ⊗ₘ L₀))
    (hπBand : ∀ a, π a ≪ physicalForwardControl x₀ y₀ (r ⊗ₘ L₀)) :
    ∃ B : (n : ℕ) → Kernel A ((Fin (n+1) → X) × (Fin (n+1) → Y)),
      ∀ a, let C : PhysicalPathBank X Y := fun n => B n a
        pathStartLaw C univ = σ a univ - π a univ ∧
        pathStartLaw C ≤ α a - (π a).fst ∧ pathEndLaw C ≤ β a - (π a).snd ∧
        pathBackwardLaw C ≤ π a ∧
        (∀ n, ∀ᵐ w ∂C n, (∀ i : Fin (n+1), (a,(w.1 i,w.2 i)) ∈ R) ∧
          (∀ i : Fin n, (a,(w.1 i.succ,w.2 i.castSucc)) ∈ R)) ∧
        ∀ n (i j : Fin (n+1)), ((C n).map (fun w => (w.1 i,w.2 j))) ≪
          physicalForwardControl x₀ y₀ (r ⊗ₘ L₀) := by
  let L := leftTag X Y
  have hL : MeasurableSet L := measurable_leftTag
  let Γ : Kernel A (TaggedNode X Y × TaggedNode X Y) :=
    σ.map (forwardTag x₀ y₀) + π.map (reverseTag x₀ y₀)
  let _ : IsFiniteKernel Γ := by unfold Γ; infer_instance
  have hΓ (a : A) : Γ a = directedBipartiteFlow x₀ y₀ (σ a) (π a) := by
    rw [show Γ = _ from rfl,add_apply,Kernel.map_apply σ (measurable_forwardTag x₀ y₀),
      Kernel.map_apply π (measurable_reverseTag x₀ y₀)]
    rfl
  let d (a : A) := σ a univ - π a univ
  have hd : Measurable d := (σ.measurable_coe MeasurableSet.univ).sub (π.measurable_coe MeasurableSet.univ)
  have hBound (a : A) : d a ≤ directedEndpointMeasure (Γ a) (L ×ˢ Lᶜ) := by
    have h := directed_cut_gain (Γ a) L hL
    obtain ⟨h1,h2⟩ := directedBipartiteFlow_left_balances x₀ y₀ (σ a) (π a)
    have hF := (congrArg (fun μ : Measure (TaggedNode X Y × TaggedNode X Y) => μ.fst L) (hΓ a)).trans h1
    have hS := (congrArg (fun μ : Measure (TaggedNode X Y × TaggedNode X Y) => μ.snd L) (hΓ a)).trans h2
    rwa [hF,hS] at h
  obtain ⟨H,hMass,hH⟩ := physical_parametric_directed_cut_kernels Γ L hL d hd hBound
  let B (k : ℕ) := (H (2*k)).map (readTaggedWord k)
  refine ⟨B,?_⟩
  intro a
  let P (x : X) (y : Y) := (a,(x,y)) ∈ R
  have hP : MeasurableSet {z : X × Y | P z.1 z.2} := measurable_prodMk_left hR
  let η (n : ℕ) := H n a
  have hEta (n : ℕ) :
      η n ≤ traceExit (directedBipartiteFlow x₀ y₀ (σ a) (π a)).condKernel
        (directedAcceptance (directedBipartiteFlow x₀ y₀ (σ a) (π a)))
        ((directedBipartiteFlow x₀ y₀ (σ a) (π a)).fst -
          directedCommon (directedBipartiteFlow x₀ y₀ (σ a) (π a))) n ∧
      η n ((fun z : TraceHistory (TaggedNode X Y) (n+1) => (traceFirst (n+1) z,traceLast (n+1) z)) ⁻¹'
        (L ×ˢ Lᶜ))ᶜ = 0 := by
    have hh := hH a n
    exact ⟨hh.1.trans_eq (param_traceExit_congr_measure (hΓ a) n),hh.2⟩
  let C (k : ℕ) := (η (2*k)).map (readTaggedWord k)
  have hB (k : ℕ) : B k a = C k := Kernel.map_apply _ (measurable_readTaggedWord k) a
  obtain ⟨hCross,hOdd,hMass',hWord⟩ := directed_physical_word_bank_from_crossing
    P hP x₀ y₀ (σ a) (π a) (hσ a) (hπ a) η (hMass a) hEta
  have hCross' (n : ℕ) : ∀ᵐ w ∂η n, traceFirst (n+1) w ∈ L ∧ traceLast (n+1) w ∉ L :=
    (hCross n).mono (fun _ hw => ⟨hw.1,fun he => Bool.noConfusion (hw.2.symm.trans he)⟩)
  obtain ⟨hStart,hEnd⟩ := directed_cut_selected_endpoint_budgets
    (directedBipartiteFlow x₀ y₀ (σ a) (π a)) L hL η (fun n => (hEta n).1) hCross'
  obtain ⟨hA,hD⟩ := bipartite_residual_endpoint_budgets x₀ y₀ (σ a) (π a) (α a) (β a)
    (hσX a) (hπX a) (hσY a) (hπY a) _ _ hStart hEnd
  have hBack := directed_typed_bank_backward_le x₀ y₀ (σ a) (π a) P hP (hσ a) (hπ a)
    η (fun n => (hEta n).1) (fun k => (hCross (2*k)).mono (fun _ hw => hw.1))
  have he : (fun n => B n a) = C := funext hB
  rw [he]
  dsimp only
  refine ⟨(pathBank_start_mass C).trans hMass',(pathBank_start_read η hOdd).le.trans hA,
    (pathBank_end_read η hOdd).le.trans hD,hBack,hWord,?_⟩
  intro n i j
  have hγ := tagged_directed_flow_control x₀ y₀ (r ⊗ₘ L₀) hSym (σ a) (π a) (hσBand a) (hπBand a)
  exact controlled_readTaggedWord_all_pairs x₀ y₀ (σ a) (π a) r L₀ hγ hLag hDiag hSym hStat
    n (η (2*n)) (hEta (2*n)).1 ((hCross (2*n)).mono (fun _ hw => hw.1)) i j


end MovingPhysicalControl


section FixedCutBorelPackaging

variable {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def crossPair (n : ℕ) (i j : Fin (n+1)) (z : PairInput n X Y) : X × Y :=
  (z.1 i,z.2 j)

theorem measurable_crossPair (n : ℕ) (i j : Fin (n+1)) :
    Measurable (crossPair (X:=X) (Y:=Y) n i j) :=
  ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply j).comp measurable_snd)

theorem cross_pairs_avoid_null (C : Measure (X × Y))
    {n : ℕ} (P : Measure (PairInput n X Y))
    (ha : ∀ i j, P.map (crossPair n i j) ≪ C)
    (N : Set (X × Y)) (hN : C N = 0) :
    ∀ᵐ z ∂P, ∀ i j, crossPair n i j z ∉ N := by
  refine ae_all_iff.2 (fun i => ae_all_iff.2 (fun j => ?_))
  have he : ∀ᵐ x ∂P.map (crossPair n i j), x ∉ N := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using ha i j hN
  exact ae_of_ae_map (measurable_crossPair n i j).aemeasurable he

/-- The selected Borel shortening is fixed before the input law. If
every original cross-slot pair is controlled by C, omitting a C-null
part of the legal relation changes neither legality nor shortcut
freeness for the original, possibly only analytic, relation. -/
theorem fixed_core_controlled_shortening
    (S D : Set (X × Y)) (hD : MeasurableSet D) (hSub : D ⊆ S)
    (C : Measure (X × Y)) (hFull : C (S \ D) = 0) (n : ℕ)
    [MeasurableSpace T] (observe : (k : ℕ) → (Fin k → X × Y) → T)
    (hObs : ∀ k, Measurable (observe k)) :
    ∃ F : PairInput n X Y → T, Measurable F ∧
      ∀ (P : Measure (PairInput n X Y)),
      (∀ i j, P.map (crossPair n i j) ≪ C) →
      (∀ᵐ z ∂P, IsAlternating (fun x y => (x,y) ∈ S) (rawWord n z)) →
      ∀ (N : Set (X × Y)), C N = 0 →
      ∀ᵐ z ∂P,
        ∃ (q : List (X × Y)) (ids : List (Fin (n+1) × Fin (n+1))),
          q = ids.map (pairMap z.1 z.2) ∧
          IsAlternating (fun x y => (x,y) ∈ D) q ∧ IsShortcutFree (fun x y => (x,y) ∈ S) q ∧
          ((q.length-1 : ℕ) : ℝ≥0∞) ≤ physicalRepairDepth S ∧
          pathFirst q = pathFirst (rawWord n z) ∧ pathLast q = pathLast (rawWord n z) ∧
          (pathBackward q).Sublist (pathBackward (rawWord n z)) ∧ q.length ≤ (rawWord n z).length ∧
          F z = observe q.length q.get ∧ ∀ u ∈ q, ∀ v ∈ q, (u.1,v.2) ∉ N := by
  classical
  obtain ⟨F,hF,hq⟩ := measurable_path_compress_observable_provenance n (fun x y => (x,y) ∈ D)
    (by simpa using hD) observe hObs
  refine ⟨F,hF,?_⟩
  intro P ha hInput N hN
  filter_upwards [hInput,cross_pairs_avoid_null C P ha (S \ D) hFull,
     cross_pairs_avoid_null C P ha N hN] with z hz hDiff hNall
  have hRel : (fun i j => (z.1 i,z.2 j) ∈ S) = (fun i j => (z.1 i,z.2 j) ∈ D) :=
    funext (fun i => funext (fun j => propext ⟨fun hs =>
      Classical.byContradiction (fun hd => hDiff i j ⟨hs,hd⟩),fun hd => hSub hd⟩))
  have hp : IsAlternating (fun x y => (x,y) ∈ D) (rawWord n z) := by
    have hd : (diagonalIndices n).map (pairMap z.1 z.2) = rawWord n z := diagonalIndices_map n z
    rw [← hd] at hz ⊢
    apply (alternating_pairMap_iff (fun x y => (x,y) ∈ D) z.1 z.2 _).mpr
    rw [← hRel]
    exact (alternating_pairMap_iff (fun x y => (x,y) ∈ S) z.1 z.2 _).mp hz
  obtain ⟨q,ids,hi,hAlt,hShort,hStart,hEnd,hBack,hLength,hEq⟩ := hq z hp
  have hFree : IsShortcutFree (fun x y => (x,y) ∈ S) q := by
    rw [hi] at hShort ⊢
    apply shortcutFree_pairMap (fun x y => (x,y) ∈ S) z.1 z.2
    rw [hRel]
    exact shortcutFree_pairMap_pull (fun x y => (x,y) ∈ D) z.1 z.2 ids hShort
  have hAltS : IsAlternating (fun x y => (x,y) ∈ S) q :=
    ⟨hAlt.1,fun _ h => hSub (hAlt.2.1 _ h),fun _ h => hSub (hAlt.2.2 _ h)⟩
  have hOrder := (physicalRepairDepth_le_iff S _).mp (le_refl _) _ hAltS hFree
  refine ⟨q,ids,hi,hAlt,hFree,hOrder,hStart,hEnd,hBack,hLength,hEq,?_⟩
  intro u hu v hv
  rw [hi] at hu hv
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
  exact hNall a.1 b.2


private theorem measurable_packedAvoid (N : Set (X × Y)) (hN : MeasurableSet N) :
    MeasurableSet {p : PackedPath X Y | ∀ i : Fin p.1, p.2 i ∉ N} := by
  apply measurableSet_sigma_iff.2
  intro k
  have he : (@Sigma.mk ℕ (fun n => Fin n → X × Y) k) ⁻¹'
      {p : PackedPath X Y | ∀ i : Fin p.1, p.2 i ∉ N} =
    ⋂ i : Fin k, (fun w : Fin k → X × Y => w i) ⁻¹' Nᶜ := by
    ext w
    simp
  rw [he]
  exact MeasurableSet.iInter (fun i => (measurable_pi_apply i) hN.compl)

private theorem packed_forward_ac (Q : Measure (PackedPath X Y)) (C : Measure (X × Y))
    (hQ : ∀ (N : Set (X × Y)), MeasurableSet N → C N = 0 →
      ∀ᵐ p ∂Q, ∀ i, p.2 i ∉ N) :
    pathForwardLaw (packedPathBank Q) ≪ C := by
  apply Measure.AbsolutelyContinuous.mk
  intro N hN hZero
  have hh : ∀ᵐ z ∂pathForwardLaw (packedPathBank Q), z ∉ N := by
    rw [pathForwardLaw,Measure.ae_sum_iff]
    intro n
    rw [← Measure.sum_fintype,Measure.ae_sum_iff]
    intro i
    have he : ∀ᵐ w ∂Q.comap (Sigma.mk (n+1)), w i ∉ N :=
      (packedAE_each_fibre (hQ N hN hZero) (n+1)).mono (fun _ h => h i)
    unfold packedPathBank
    rw [Measure.map_map (measurable_pathFwd n i) (measurable_splitPackedWord _)]
    exact (ae_map_iff ((measurable_pathFwd n i).comp (measurable_splitPackedWord _)).aemeasurable hN.compl).mpr he
  simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hh

/-- Exact depth cap and original physical budgets after shortening,
while the entire added forward measure stays in the prescribed band. -/
theorem fixed_core_controlled_packer
    (S D : Set (X × Y)) (hD : MeasurableSet D) (hSub : D ⊆ S)
    (C : Measure (X × Y)) (hFull : C (S \ D) = 0) (x₀ : X) (y₀ : Y)
    : ∃ F : (n : ℕ) → PairInput n X Y → PackedPath X Y,
      (∀ n, Measurable (F n)) ∧ ∀ (B : PhysicalPathBank X Y),
      (∀ n i j, (B n).map (crossPair n i j) ≪ C) →
      (∀ n, ∀ᵐ z ∂B n, IsAlternating (fun x y => (x,y) ∈ S) (rawWord n z)) →
      let Q := packedPathBank (Measure.sum (fun n => (B n).map (F n)))

      pathStartLaw Q = pathStartLaw B ∧ pathEndLaw Q = pathEndLaw B ∧
      pathBackwardLaw Q ≤ pathBackwardLaw B ∧
      (∀ n : ℕ, physicalRepairDepth S < (n : ℝ≥0∞) → Q n = 0) ∧
      (∀ᵐ z ∂pathForwardLaw Q, z ∈ S) ∧ pathForwardLaw Q ≪ C := by
  let obs (k : ℕ) (w : Fin k → X × Y) : PackedPath X Y := ⟨k,w⟩
  have hObs (k : ℕ) : Measurable (obs k) :=
    measurable_sigma_mk_local (W:=fun i : ℕ => Fin i → X × Y) k
  choose F hFm hFprop using fun n => fixed_core_controlled_shortening S D hD hSub C hFull n obs hObs
  refine ⟨F,hFm,?_⟩
  intro B hBand hAlt Q
  have hCore (n : ℕ) : ∀ᵐ w ∂B n, ∃ q : List (X × Y), q ≠ [] ∧
      (∀ e ∈ q, e ∈ D) ∧ ((q.length-1 : ℕ) : ℝ≥0∞) ≤ physicalRepairDepth S ∧
      pathFirst q = pathFirst (rawWord n w) ∧ pathLast q = pathLast (rawWord n w) ∧
      (pathBackward q).Sublist (pathBackward (rawWord n w)) ∧ F n w = ⟨q.length,q.get⟩ := by
    filter_upwards [hFprop n (B n) (hBand n) (hAlt n) ∅ (measure_empty)] with w hw
    obtain ⟨q,_,_,he,_,hd,hf,hl,hback,_,hEq,_⟩ := hw
    exact ⟨q,he.1,he.2.1,hd,hf,hl,hback,hEq⟩
  obtain ⟨Q',rfl,hStart,hEnd,hBack,hCap,hSupport⟩ :=
    compressPhysicalPathBank B D hD (physicalRepairDepth S) x₀ y₀ F hFm hCore
  refine ⟨hStart,hEnd,hBack,hCap,hSupport.mono (fun _ h => hSub h),?_⟩
  apply packed_forward_ac
  intro N hN hz
  apply Measure.ae_sum_iff.2
  intro n
  apply (ae_map_iff (hFm n).aemeasurable (measurable_packedAvoid N hN)).mpr
  filter_upwards [hFprop n (B n) (hBand n) (hAlt n) N hz] with w hw
  obtain ⟨q,_,_,_,_,_,_,_,_,_,hEq,hNo⟩ := hw
  rw [hEq]
  intro i
  exact hNo _ (List.get_mem _ i) _ (List.get_mem _ i)

/-- Exact depth cap and original physical budgets after shortening,
while the entire added forward measure stays in the prescribed band. -/
theorem fixed_core_controlled_path_bank
    (S D : Set (X × Y)) (hD : MeasurableSet D) (hSub : D ⊆ S)
    (C : Measure (X × Y)) (hFull : C (S \ D) = 0) (x₀ : X) (y₀ : Y)
    (B : PhysicalPathBank X Y)
    (hBand : ∀ n i j, (B n).map (crossPair n i j) ≪ C)
    (hAlt : ∀ n, ∀ᵐ z ∂B n, IsAlternating (fun x y => (x,y) ∈ S) (rawWord n z)) :
    ∃ Q : PhysicalPathBank X Y,
      pathStartLaw Q = pathStartLaw B ∧ pathEndLaw Q = pathEndLaw B ∧
      pathBackwardLaw Q ≤ pathBackwardLaw B ∧
      (∀ n : ℕ, physicalRepairDepth S < (n : ℝ≥0∞) → Q n = 0) ∧
      (∀ᵐ z ∂pathForwardLaw Q, z ∈ S) ∧ pathForwardLaw Q ≪ C := by
  obtain ⟨F,_,h⟩ := fixed_core_controlled_packer S D hD hSub C hFull x₀ y₀
  exact ⟨_,h B hBand hAlt⟩

theorem controlled_physical_flip_from_raw
    (S D : Set (X × Y)) (hD : MeasurableSet D) (hSub : D ⊆ S)
    (C : Measure (X × Y)) (hFull : C (S \ D) = 0) (x₀ : X) (y₀ : Y)
    (a : Measure X) (b : Measure Y) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (π : Measure (X × Y)) [IsFiniteMeasure π] (hπC : π ≪ C)
    (hπX : π.fst ≤ a) (hπY : π.snd ≤ b) (hπ : ∀ᵐ z ∂π, z ∈ S)
    (B : PhysicalPathBank X Y)
    (hBand : ∀ n i j, (B n).map (crossPair n i j) ≪ C)
    (hAlt : ∀ n, ∀ᵐ z ∂B n, IsAlternating (fun x y => (x,y) ∈ S) (rawWord n z))
    (hStart : pathStartLaw B ≤ a - π.fst) (hEnd : pathEndLaw B ≤ b - π.snd)
    (hBack : pathBackwardLaw B ≤ π) :
    ∃ Q : PhysicalPathBank X Y,
      let ρ := flipPhysicalPaths π Q
      ∃ fin : IsFiniteMeasure ρ, letI := fin
      ρ.fst ≤ a ∧ ρ.snd ≤ b ∧ (∀ᵐ z ∂ρ, z ∈ S) ∧ ρ ≪ C ∧
      ρ univ = π univ + pathStartLaw B univ ∧
      (ρ.toSignedMeasure - π.toSignedMeasure).totalVariation univ ≤
        pathStartLaw B univ + 2*min (physicalRepairDepth S*pathStartLaw B univ) (π univ) := by
  obtain ⟨Q,hQA,hQB,hQBack,hQCap,hR,hAC⟩ :=
    fixed_core_controlled_path_bank S D hD hSub C hFull x₀ y₀ B hBand hAlt
  obtain ⟨hf,hX,hY,hLegal,hGain,hCost⟩ := flipPhysicalPaths_certificate π Q a b
    (hQBack.trans hBack) (hQA.symm ▸ hStart) (hQB.symm ▸ hEnd) hπX hπY
    (fun x y => (x,y) ∈ S) hπ hR (physicalRepairDepth S) hQCap
  have hPres : flipPhysicalPaths π Q ≪ C := by
    unfold flipPhysicalPaths
    apply Measure.AbsolutelyContinuous.add_left_iff.2
    exact ⟨(Measure.absolutelyContinuous_of_le Measure.sub_le).trans hπC,hAC⟩
  exact ⟨Q,hf,hX,hY,hLegal,hPres,by simpa only [hQA] using hGain,
    by simpa only [hQA] using hCost⟩


end FixedCutBorelPackaging

section FixedCutBorelRepair
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]

/-- Borel positive repair with a fixed physical control, using only
the fixed Borel core of the original arc relation. The variation
bound uses the original (not the core) depth. -/
theorem physical_parametric_controlled_repair
    (S D : Set (X × Y)) (hD : MeasurableSet D) (hSub : D ⊆ S)
    (x₀ : X) (y₀ : Y)
    (r : Measure (TaggedNode X Y)) [IsFiniteMeasure r]
    (L : Kernel (TaggedNode X Y) (TaggedNode X Y)) [IsMarkovKernel L]
    (hLag : ∀ z, (L ∘ₖ L) z ≪ L z) (hDiag : ∀ z, Kernel.id z ≪ L z)
    (hSym : (r ⊗ₘ L).map Prod.swap = r ⊗ₘ L) (hStat : L ∘ₘ r = r)
    (hFull : physicalForwardControl x₀ y₀ (r ⊗ₘ L) (S \ D) = 0)
    (σ π : Kernel A (X × Y)) [IsFiniteKernel σ] [IsFiniteKernel π]
    (α : Kernel A X) (β : Kernel A Y) [IsFiniteKernel α] [IsFiniteKernel β]
    (hσX : ∀ a, (σ a).fst ≤ α a) (hσY : ∀ a, (σ a).snd ≤ β a)
    (hπX : ∀ a, (π a).fst ≤ α a) (hπY : ∀ a, (π a).snd ≤ β a)
    (hσS : ∀ a, ∀ᵐ z ∂σ a, z ∈ S) (hπS : ∀ a, ∀ᵐ z ∂π a, z ∈ S)
    (hσC : ∀ a, σ a ≪ physicalForwardControl x₀ y₀ (r ⊗ₘ L))
    (hπC : ∀ a, π a ≪ physicalForwardControl x₀ y₀ (r ⊗ₘ L)) :
    ∃ P : (n : ℕ) → Kernel A (PairInput n X Y),
    ∃ ρ : Kernel A (X × Y), ∃ (_ : IsFiniteKernel ρ),
      ∀ a, let B : PhysicalPathBank X Y := fun n => P n a
        let δ := σ a univ - π a univ
        pathStartLaw B univ = δ ∧ pathStartLaw B ≤ α a - (π a).fst ∧
        pathEndLaw B ≤ β a - (π a).snd ∧ pathBackwardLaw B ≤ π a ∧
        (∀ k : ℕ, (∑' n : ℕ, if k < n then B n univ else 0) ≤ π a univ / (k+1 : ℕ)) ∧
        ρ a = flipPhysicalPaths (π a) B ∧
        (ρ a).fst ≤ α a ∧ (ρ a).snd ≤ β a ∧ (∀ᵐ z ∂ρ a, z ∈ S) ∧
        ρ a ≪ physicalForwardControl x₀ y₀ (r ⊗ₘ L) ∧
        ρ a univ = π a univ + δ ∧
        ((ρ a).toSignedMeasure - (π a).toSignedMeasure).totalVariation univ ≤
          δ + 2*min (physicalRepairDepth S*δ) (π a univ) := by
  classical
  let _ : Nonempty X := ⟨x₀⟩
  let _ : Nonempty Y := ⟨y₀⟩
  let C := physicalForwardControl x₀ y₀ (r ⊗ₘ L)
  let R : Set (A × (X × Y)) := univ ×ˢ D
  have hR : MeasurableSet R := MeasurableSet.univ.prod hD
  have toCore (μ : Measure (X × Y)) (hAC : μ ≪ C) (hS : ∀ᵐ z ∂μ, z ∈ S) (a : A) :
      ∀ᵐ z ∂μ, (a,z) ∈ R := by
    have hn : ∀ᵐ z ∂μ, z ∉ S \ D := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using hAC hFull
    filter_upwards [hS,hn] with z hz hNot
    have hzD : z ∈ D := Classical.byContradiction (fun h => hNot ⟨hz,h⟩)
    exact ⟨mem_univ a,hzD⟩
  obtain ⟨W,hW⟩ := physical_parametric_raw_controlled_path_account R hR x₀ y₀ σ π α β
    hσX hσY hπX hπY (fun a => toCore (σ a) (hσC a) (hσS a) a)
    (fun a => toCore (π a) (hπC a) (hπS a) a) r L hLag hDiag hSym hStat hσC hπC
  have hWalt (a : A) (n : ℕ) :
      ∀ᵐ w ∂W n a, IsAlternating (fun x y => (x,y) ∈ S) (rawWord n w) := by
    filter_upwards [(hW a).2.2.2.2.1 n] with w hw
    refine ⟨mt List.ofFn_eq_nil_iff.1 (Nat.succ_ne_zero _),?_,?_⟩
    · intro e he
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      exact hSub (hw.1 i).2
    · rw [rawWord,pathBackward_ofFn]
      intro e he
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      exact hSub (hw.2 i).2
  obtain ⟨F,hF,hPacked⟩ := fixed_core_controlled_packer S D hD hSub C hFull x₀ y₀
  let Pk := Kernel.sum (fun n => (W n).map (F n))
  have hPk (a : A) : Pk a = Measure.sum (fun n => (W n a).map (F n)) := by
    unfold Pk
    rw [Kernel.sum_apply]
    simp only [Kernel.map_apply _ (hF _)]
  let P (n : ℕ) := (physicalKernelFibre Pk (Sigma.mk (n+1))
    (measurableEmbedding_sigma_mk_local (n+1))).map (splitPackedWord (n+1))
  have hP (a : A) : (fun n => P n a) = packedPathBank (Pk a) := by
    funext n
    rw [show P n = _ from rfl,Kernel.map_apply _ (measurable_splitPackedWord _),physicalKernelFibre_apply]
    rfl
  have hC (a : A) := hPacked (fun n => W n a) (hW a).2.2.2.2.2 (hWalt a)
  have hP' (a : A) :
      pathStartLaw (fun n => P n a) = pathStartLaw (fun n => W n a) ∧
      pathEndLaw (fun n => P n a) = pathEndLaw (fun n => W n a) ∧
      pathBackwardLaw (fun n => P n a) ≤ pathBackwardLaw (fun n => W n a) ∧
      (∀ n : ℕ, physicalRepairDepth S < (n : ℝ≥0∞) → P n a = 0) ∧
      (∀ᵐ z ∂pathForwardLaw (fun n => P n a), z ∈ S) ∧
      pathForwardLaw (fun n => P n a) ≪ C := by
    have he (n : ℕ) := congrFun (hP a) n
    simpa only [hP a,he,hPk a] using hC a
  let back := Kernel.sum (fun n => Kernel.sum (fun i : Fin n => (P n).map (pathBwd n i)))
  let fwd := Kernel.sum (fun n => Kernel.sum (fun i : Fin (n+1) => (P n).map (pathFwd n i)))
  have hBack (a : A) : back a = pathBackwardLaw (fun n => P n a) := by
    unfold back pathBackwardLaw
    simp_rw [Kernel.sum_apply,Kernel.map_apply _ (measurable_pathBwd _ _),Measure.sum_fintype]
  have hFwd (a : A) : fwd a = pathForwardLaw (fun n => P n a) := by
    unfold fwd pathForwardLaw
    simp_rw [Kernel.sum_apply,Kernel.map_apply _ (measurable_pathFwd _ _),Measure.sum_fintype]
  have hBwd (a : A) : pathBackwardLaw (fun n => P n a) ≤ π a :=
    ((hP' a).2.2.1).trans (hW a).2.2.2.1
  have hBK : back ≤ π := fun a => (hBack a).symm ▸ hBwd a
  let _ : IsFiniteKernel back := isFiniteKernel_of_le hBK
  let ρ := physicalKernelSub π back hBK + fwd
  have hρ (a : A) : ρ a = flipPhysicalPaths (π a) (fun n => P n a) := by
    unfold ρ
    rw [add_apply,physicalKernelSub_apply,hBack,hFwd,flipPhysicalPaths]
  have hEnds (a : A) : pathStartLaw (fun n => P n a) univ = σ a univ - π a univ ∧
      pathStartLaw (fun n => P n a) ≤ α a - (π a).fst ∧ pathEndLaw (fun n => P n a) ≤ β a - (π a).snd := by
    rw [(hP' a).1,(hP' a).2.1]
    exact ⟨(hW a).1,(hW a).2.1,(hW a).2.2.1⟩
  have hCert (a : A) := flipPhysicalPaths_certificate (π a) (fun n => P n a) (α a) (β a)
    (hBwd a) (hEnds a).2.1 (hEnds a).2.2 (hπX a) (hπY a)
    (fun x y => (x,y) ∈ S) (hπS a) (hP' a).2.2.2.2.1
    (physicalRepairDepth S) (hP' a).2.2.2.1
  have hFinite : IsFiniteKernel ρ := by
    refine ⟨α.bound,α.bound_lt_top,?_⟩
    intro a
    obtain ⟨_,hA,_,_,_,_⟩ := hCert a
    rw [hρ]
    exact (show (flipPhysicalPaths (π a) (fun n => P n a)) univ ≤ α a univ by
      have he := hA univ
      rwa [Measure.fst_univ] at he).trans (α.measure_le_bound a _)
  let _ := hFinite
  refine ⟨P,ρ,hFinite,?_⟩
  intro a
  refine ⟨(hEnds a).1,(hEnds a).2.1,(hEnds a).2.2,hBwd a,?_,hρ a,?_⟩
  · intro k
    apply (pathBank_tail_mass (fun n => P n a) k).trans
    have h := hBwd a univ
    gcongr
  · obtain ⟨_,hα,hβ,hSupport,hMass,hVar⟩ := hCert a
    simp only [hρ a]
    rw [(hEnds a).1] at hMass hVar
    refine ⟨hα,hβ,hSupport,?_,hMass,hVar⟩
    unfold flipPhysicalPaths
    exact Measure.AbsolutelyContinuous.add_left_iff.2
      ⟨(Measure.absolutelyContinuous_of_le Measure.sub_le).trans (hπC a),(hP' a).2.2.2.2.2⟩

end FixedCutBorelRepair

#print axioms physical_parametric_controlled_repair
#print axioms physical_parametric_raw_controlled_path_account
#print axioms physical_control_iff_tagged_control
#print axioms controlled_readTaggedWord_all_pairs
#print axioms directed_exits_all_pairs_controlled
#print axioms markov_kernel_ac_of_pair
end InvariantsUniversality.Transport.SharpRepair
