module
public import StrictDyadicAverage15
public import Regular13
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP.Uniform
variable {b:Bool} {I:Type} [Fintype I]
theorem away_tail {P:(I→ℝ)→ℝ→Prop} (h:Away P) (x:I→ℝ):∀ᶠ t in atTop,P x t:=by
  obtain ⟨_,hg⟩:=h
  obtain ⟨s,_,ok⟩:=hg x
  obtain ⟨U,hu⟩:=s.finite_toSet.bddAbove
  exact (eventually_gt_atTop U).mono (fun t ht=>ok t (fun hs=>ht.not_ge (hu hs)))

theorem test_tail (u:Scalar b) {P:(I→ℝ)→ℝ→Prop} (h:Test b P) (x:I→ℝ):
    ∃U:ℝ,(∀t∈Ioi U,P x t)∨(∀t∈Ioi U,¬P x t):=by
  obtain ⟨U,good⟩:=eventually_atTop.mp (away_tail (cuts u h) x)
  have sub:Ioi U⊆interior {t|P x t}∪interior {t|¬P x t}:=fun t ht=>good t ht.le
  have dis:Disjoint (interior {t|P x t}) (interior {t|¬P x t}):=disjoint_left.mpr
    fun _ ha hb=>(interior_subset hb) (interior_subset ha)
  refine ⟨U,?_⟩
  exact (isPreconnected_Ioi.subset_or_subset isOpen_interior isOpen_interior dis sub).imp
    (fun z t ht=>interior_subset (z ht)) (fun z t ht=>interior_subset (z ht))

theorem scalar_regular_tail (u:Scalar b) {F:(I→ℝ)→ℝ→ℝ} (hf:MapR b F) (x:I→ℝ):
    ∃U:ℝ,(∀t∈Ioi U,ContDiffAt ℝ 2 (F x) t) ∧
     (MonotoneOn (deriv (F x)) (Ioi U) ∨AntitoneOn (deriv (F x)) (Ioi U)) := by
  let G x:=deriv (F x)
  let H x:=deriv (G x)
  have hG:MapR b G:=hf.derive
  have hH:MapR b H:=hG.derive
  have one:=away_tail (regular u hf) x
  have two:=away_tail (regular u (F:=G) hG) x
  have three:=away_tail (regular u (F:=H) hH) x
  obtain ⟨M,sgn⟩:=test_tail u (P:=fun x t=>H x t<0) hH.negative x
  obtain ⟨U,s⟩:=eventually_atTop.mp ((((one.and two).and three).and (eventually_ge_atTop M)))
  have diff (t) (ht:t∈Ioi U):DifferentiableAt ℝ (F x) t:=((s t ht.le).1.1).1
  have d1 (t) (ht:t∈Ioi U):DifferentiableAt ℝ (deriv (F x)) t:=((s t ht.le).1.1).2
  have d2 (t) (ht:t∈Ioi U):DifferentiableAt ℝ (deriv (deriv (F x))) t:=(s t ht.le).1.2
  have geM:M≤U:=(s U le_rfl).2
  have smooth:ContDiffOn ℝ 2 (F x) (Ioi U):=by
    change ContDiffOn ℝ ((1:WithTop ℕ∞)+1) (F x) (Ioi U)
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht=>(diff t ht).differentiableWithinAt,by simp,?_⟩
    change ContDiffOn ℝ ((0:WithTop ℕ∞)+1) _ _
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun t ht=>(d1 t ht).differentiableWithinAt,by simp,contDiffOn_zero.mpr (fun t ht=>(d2 t ht).continuousAt.continuousWithinAt)⟩
  refine ⟨U,fun t ht=>smooth.contDiffAt (isOpen_Ioi.mem_nhds ht),?_⟩
  rcases sgn with neg|pos
  · right
    apply antitoneOn_of_deriv_nonpos (convex_Ioi U) (fun t ht=>(d1 t ht).continuousAt.continuousWithinAt)
    · intro t ht;exact (d1 t (interior_subset ht)).differentiableWithinAt
    · exact fun t ht=>(neg t (geM.trans_lt (interior_subset ht))).le
  · left
    apply monotoneOn_of_deriv_nonneg (convex_Ioi U) (fun t ht=>(d1 t ht).continuousAt.continuousWithinAt)
    · intro t ht;exact (d1 t (interior_subset ht)).differentiableWithinAt
    · exact fun t ht=>le_of_not_gt (pos t (geM.trans_lt (interior_subset ht)))

theorem definable_cancellation (u:Scalar b) {F:(I→ℝ)→ℝ→ℝ} (hf:MapR b F) (x:I→ℝ)
    (j:ℕ) {c:ℝ} (p:c≠0) (asym:Tendsto (fun t=>F x t/t^(j+1)) atTop (𝓝 c)) :
    (∃C:ℝ,0<C ∧∀ᶠ T in atTop,‖dyadicMean (wave (F x)) T‖≤C/T^(j+1)) ∧ Tendsto (dyadicMean (wave (F x))) atTop (𝓝 0) := by
  obtain ⟨U,sm,mo⟩:=scalar_regular_tail u hf x
  exact dyadic_cancellation _ j p asym sm mo
end EAC.ResultI.Phase15
end
