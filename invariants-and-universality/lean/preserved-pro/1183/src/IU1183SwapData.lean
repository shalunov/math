module
public import IU1183Swap
public import IU1183Motion
public import Mathlib.Topology.MetricSpace.PiNat
@[expose] public section
open Set MeasureTheory Filter Function Topology
open scoped Classical ENNReal symmDiff
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open EventMeasureAlgebra
set_option maxHeartbeats 900000
variable {X J : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
namespace MapSpace

theorem proxy_lipschitz (a a' b b' z z' : MapSpace μ J) :
    dist (proxy a b z) (proxy a' b' z') ≤ dist a a' + dist b b' + dist z z' := by
  obtain ⟨a,rfl⟩ := mkLabel_surj μ J a
  obtain ⟨a',rfl⟩ := mkLabel_surj μ J a'
  obtain ⟨b,rfl⟩ := mkLabel_surj μ J b
  obtain ⟨b',rfl⟩ := mkLabel_surj μ J b'
  obtain ⟨z,rfl⟩ := mkLabel_surj μ J z
  obtain ⟨z',rfl⟩ := mkLabel_surj μ J z'
  rw [proxy_mk,proxy_mk,dist_mkLabel,dist_mkLabel,dist_mkLabel,dist_mkLabel]
  let A := {x | a.val x ≠ a'.val x}
  let B := {x | b.val x ≠ b'.val x}
  let Z := {x | z.val x ≠ z'.val x}
  refine (measureReal_mono (s₂ := A ∪ B ∪ Z) ?_ (measure_ne_top _ _)).trans ?_
  · intro x hx
    by_cases ha : a.val x = a'.val x
    · by_cases hb : b.val x = b'.val x
      · by_cases hz : z.val x = z'.val x
        · exact False.elim (hx (by rw [LabelFn.proxy_val,LabelFn.proxy_val,ha,hb,hz]))
        · exact Or.inr hz
      · exact Or.inl (Or.inr hb)
    · exact Or.inl (Or.inl ha)
  · exact (measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)

variable {D : Type*} [TopologicalSpace D] {a b z : D → MapSpace μ J} {c : D → EventMeasureAlgebra μ}

theorem continuous_cutSwap (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hz : Continuous z) : Continuous (fun d => cutSwap (a d) (b d) (c d) (z d)) := by
  refine continuous_iff_continuousAt.mpr fun d => tendsto_iff_dist_tendsto_zero.mpr ?_
  have h := ((((tendsto_iff_dist_tendsto_zero.mp (ha.tendsto d)).add
    (tendsto_iff_dist_tendsto_zero.mp (hb.tendsto d))).add
    (tendsto_iff_dist_tendsto_zero.mp (hc.tendsto d))).add
    (tendsto_iff_dist_tendsto_zero.mp (hz.tendsto d)))
  rw [zero_add,zero_add,zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => dist_nonneg)
    (fun _ => cutSwap_lipschitz _ _ _ _ _ _ _ _)

theorem continuous_proxy (ha : Continuous a) (hb : Continuous b) (hz : Continuous z) :
    Continuous (fun d => proxy (a d) (b d) (z d)) := by
  refine continuous_iff_continuousAt.mpr fun d => tendsto_iff_dist_tendsto_zero.mpr ?_
  have h := (((tendsto_iff_dist_tendsto_zero.mp (ha.tendsto d)).add
    (tendsto_iff_dist_tendsto_zero.mp (hb.tendsto d))).add
    (tendsto_iff_dist_tendsto_zero.mp (hz.tendsto d)))
  rw [zero_add,zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => dist_nonneg)
    (fun _ => proxy_lipschitz _ _ _ _ _ _)

#print axioms cutSwap_involutive
#print axioms cutSwap_top
#print axioms cutSwap_bot
#print axioms proxy_cutSwap
#print axioms proxy_self
#print axioms dist_proxy
#print axioms cutSwap_dist
#print axioms cutSwap_lipschitz
#print axioms proxy_lipschitz
#print axioms continuous_proxy
#print axioms continuous_cutSwap
end MapSpace

open MapSpace

theorem mapSpace_swapData (μ : Measure X) [IsFiniteMeasure μ] (ha : Splittable μ) (J : Type*) :
    SwapData (MapSpace μ J) := by
  obtain ⟨C,hC,h₀,h₁,hc⟩ := vote_cut μ ha
  let d := fun t => ofSet μ (hC t)
  have h1 : d 1 = ⊤ := by
    rw [← ofSet_top μ]
    exact (ofSet_eq_iff μ _ _).mpr (Eventually.of_forall fun x => congrArg (· x) (h₁ _ (by norm_num)))
  have h0 (t : ℝ) (ht : t ≤ 0) : d t = ⊥ := by
    rw [← ofSet_bot μ]
    exact (ofSet_eq_iff μ _ _).mpr (Eventually.of_forall fun x => congrArg (· x) (h₀ t (by linarith)))
  refine ⟨proxy,fun x y t => cutSwap x y (d t),
    continuous_proxy continuous_fst continuous_snd.fst continuous_snd.snd,
    continuous_cutSwap continuous_fst continuous_snd.fst (hc.comp continuous_snd.snd.fst)
      continuous_snd.snd.snd,proxy_self,dist_proxy,fun x y t z => proxy_cutSwap x y (d t) z,
    fun x y t => cutSwap_involutive x y (d t),?_,?_,fun x y t z =>
      (cutSwap_dist x y (d t) z).trans (min_le_right _ _)⟩
  · intro x y
    change cutSwap x y (d 1) x = y
    rw [h1,cutSwap_top]
  · intro x y t z ht
    change cutSwap x y (d t) z = z
    rw [h0 t ht,cutSwap_bot]

/-- Use one time for all strata. The chosen compatible product metric
respects the pointwise displacement bounds. -/
theorem pi_swapData {I : Type*} [Encodable I] (Y : I → Type*) [∀ i, MetricSpace (Y i)]
    (h : ∀ i, SwapData (Y i)) :
    let : MetricSpace (∀ i, Y i) := PiCountable.metricSpace
    SwapData (∀ i, Y i) := by
  let : MetricSpace (∀ i, Y i) := PiCountable.metricSpace
  choose P S hp hs hx hd he hi hy hz hb using h
  let A := ∀ i, Y i
  have dom (a b c d : A) (h : ∀ i, dist (a i) (b i) ≤ dist (c i) (d i)) :
      dist a b ≤ dist c d := by
    rw [PiCountable.dist_eq_tsum,PiCountable.dist_eq_tsum]
    exact (PiCountable.dist_summable a b).tsum_le_tsum
      (fun i => min_le_min le_rfl (h i)) (PiCountable.dist_summable c d)
  refine ⟨fun a b z i => P i (a i) (b i) (z i), fun a b t z i => S i (a i) (b i) t (z i),
    continuous_pi fun i => ?_, continuous_pi fun i => ?_,fun a b => funext fun i => hx i _ _,
    fun a b z => dom _ _ _ _ (fun i => hd i _ _ _),
    fun a b t z => funext fun i => he i _ _ _ _,
    fun a b t z => funext fun i => hi i _ _ _ _,fun a b => funext fun i => hy i _ _,
    fun a b t z ht => funext fun i => hz i _ _ _ _ ht,
    fun a b t z => dom _ _ _ _ (fun i => hb i _ _ _ _)⟩
  · have ev : Continuous (fun x : A => x i) := continuous_apply i
    exact (hp i).comp ((ev.comp continuous_fst).prodMk
      ((ev.comp continuous_snd.fst).prodMk (ev.comp continuous_snd.snd)))
  · have ev : Continuous (fun x : A => x i) := continuous_apply i
    exact (hs i).comp ((ev.comp continuous_fst).prodMk
      ((ev.comp continuous_snd.fst).prodMk
        (continuous_snd.snd.fst.prodMk (ev.comp continuous_snd.snd.snd))))

universe u
theorem reducedProduct_swapData {b : X → Cardinal.{u}} [Encodable (Varying μ b)]
    (hs : ∀ i : Varying μ b, Splittable (μ.restrict {x | b x = i.1.1})) :
    let : MetricSpace (ReducedProduct μ b) := PiCountable.metricSpace
    SwapData (ReducedProduct μ b) :=
  pi_swapData (fun i : Varying μ b => MapSpace (μ.restrict {x | b x = i.1.1}) i.1.1.ord.ToType)
    (fun i => mapSpace_swapData _ (hs i) _)

#check mapSpace_swapData
#check reducedProduct_swapData
#print axioms mapSpace_swapData
#print axioms pi_swapData
#print axioms reducedProduct_swapData
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

