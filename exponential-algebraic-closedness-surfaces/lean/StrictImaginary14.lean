module
public import StrictPlaneSheet14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {X : Set (Vec n)} {A : Rows 2 n}

def BranchOver (X : Set (Vec n)) (A : Rows 2 n) (O : Set (Vec 2)) (s : Vec 2 → Vec n) :=
  ∀ u ∈ O, AnalyticAt ℂ s u ∧ s u ∈ X ∧ addMap A (s u) = u ∧
      ∀ᶠ x in 𝓝[X] (s u), s (addMap A x) = x

theorem addMap_neg (A : Rows 2 n) (x : Vec n) : addMap A (-x) = -addMap A x := by
  exact (integralRows_apply A _).symm.trans ((integralRows A).map_neg _ |>.trans (congrArg Neg.neg (integralRows_apply A _)))

theorem imaginaryBase_neg (v : Fin 2 → ℝ) : imaginaryBase (-v) = -imaginaryBase v := by
  ext j; simp [imaginaryBase]

theorem continuous_imaginaryBase : Continuous imaginaryBase := by unfold imaginaryBase; fun_prop

theorem reflect_branch {O : Set (Vec 2)} {s : Vec 2 → Vec n} (h : BranchOver X A O s)
    (negX : ∀ x ∈ X, -x ∈ X) :
    BranchOver X A ((fun z => -z) ⁻¹' O) (fun z => -s (-z)) := by
  intro u hu
  obtain ⟨ana,hx,hr,hl⟩ := h (-u) hu
  refine ⟨(ana.comp (analyticAt_id.neg)).neg,negX _ hx,?_,?_⟩
  · rw [addMap_neg,hr,neg_neg]
  · have ct : Tendsto (fun x : Vec n => -x) (𝓝[X] (-s (-u))) (𝓝[X] (s (-u))) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,mem_of_superset self_mem_nhdsWithin (fun x hx => negX x hx)⟩
      simpa using (continuous_neg.continuousAt (x := -s (-u))).tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [ct.eventually hl] with x hh
    simpa [addMap_neg] using congrArg Neg.neg hh

/-- A complex analytic inverse sheet meeting the imaginary base at just one
point already suffices for ordinary contact on a toric curve in dimension
three. No special sign, real trace, or whole open contact region is assumed. -/
theorem contact_of_one_imaginary {V W : Set (Point 3)} {R : Point 3 → Prop}
    {X : Set (Vec 3)} {A : Rows 2 3} (h : FiberModel V R W) (hx : InitialComponent V X)
    (hi : Indep A) (dom : Dominant X (addMap A)) (reg : (RegularFlat W A).Nonempty)
    {O : Set (Vec 2)} (op : IsOpen O) {s : Vec 2 → Vec 3} (br : BranchOver X A O s)
    (hit : ∃ v, imaginaryBase v ∈ O) : OrdinarySheet W X := by
  classical
  obtain ⟨w,hw,hn⟩ := regular_nonzero reg (positive_tropical_weight h.closed h.irred h.codim.1)
  obtain ⟨i,hi'⟩ : ∃ i, w i ≠ 0 := by by_contra! hh; exact hn (funext hh)
  let U := imaginaryBase ⁻¹' O
  have uop : IsOpen U := op.preimage continuous_imaginaryBase
  let f (v : Fin 2 → ℝ) := realTrace s v i / w i
  have local_ct (v) (hv : v ∈ U) : ContinuousAt f v :=
    (Complex.continuous_re.continuousAt.comp
      ((continuous_apply i).continuousAt.comp ((br _ hv).1.continuousAt.comp continuous_imaginaryBase.continuousAt))).div_const _
  have eq (v) (hv : v ∈ U) : realTrace s v = f v • w := by
    obtain ⟨t,ht⟩ := regular_kernel_radial h.closed h.codim.2 hw hn (realTrace s v)
      (realTrace_kernel (br _ hv).2.2.1)
    have et : f v = t := by simp [f,ht,hi']
    rwa [et]
  by_cases pos : ∃ v ∈ U, 0 < f v
  · let B := {v ∈ U | 0 < f v}
    have bop : IsOpen B := isOpen_iff_mem_nhds.mpr (fun v hv =>
      inter_mem (uop.mem_nhds hv.1) ((local_ct v hv.1).eventually (Ioi_mem_nhds hv.2)))
    obtain ⟨v,hv,hp⟩ := pos
    refine ⟨A,hi,dom,O,op,s,br,B,⟨v,hv,hp⟩,bop,fun z hz => ⟨hz.1,?_⟩⟩
    change realTrace s z ∈ _
    rw [eq z hz.1]
    exact subset_closure (regular_smul hw hz.2)
  by_cases neg : ∃ v ∈ U, f v < 0
  · let B := {v ∈ U | f v < 0}
    have bop : IsOpen B := isOpen_iff_mem_nhds.mpr (fun v hv =>
      inter_mem (uop.mem_nhds hv.1) ((local_ct v hv.1).eventually (Iio_mem_nhds hv.2)))
    obtain ⟨v,hv,hp⟩ := neg
    have nx (x : Vec 3) (hz : x ∈ X) : -x ∈ X := by
      simpa using hx.2.2.2.2.2 x hz (-1) (by norm_num)
    let O' := (fun z : Vec 2 => -z) ⁻¹' O
    let s' (z : Vec 2) := -s (-z)
    let B' := (fun z : Fin 2 → ℝ => -z) ⁻¹' B
    have ne' : B'.Nonempty := ⟨-v,by change -(-v) ∈ B; rw [neg_neg]; exact ⟨hv,hp⟩⟩
    refine ⟨A,hi,dom,O',op.preimage continuous_neg,s',reflect_branch br nx,B',ne',
      bop.preimage continuous_neg,fun z hz => ⟨?_,?_⟩⟩
    · change -imaginaryBase z ∈ O
      simpa only [← imaginaryBase_neg] using (show imaginaryBase (-z) ∈ O from hz.1)
    · have e : realTrace s' z = -realTrace s (-z) := by
        funext j; simp [realTrace,s',imaginaryBase_neg]
      change realTrace s' z ∈ _
      rw [e,eq (-z) hz.1,← neg_smul]
      exact subset_closure (regular_smul hw (neg_pos.mpr hz.2))
  · push Not at pos neg
    refine ⟨A,hi,dom,O,op,s,br,U,hit,uop,fun v hv => ⟨hv,?_⟩⟩
    change realTrace s v ∈ _
    rw [eq v hv,le_antisymm (pos v hv) (neg v hv),zero_smul]
    exact regular_zero_closure hw

end EAC.ResultI.StrictCone
end
