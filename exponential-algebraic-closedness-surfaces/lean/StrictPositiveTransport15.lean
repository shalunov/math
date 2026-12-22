module
public import StrictPositiveAtlas15
public import StrictCompactCrossings15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.StrictCone.Atlas15
variable {I M : Type} [TopologicalSpace M] [CompactSpace M] {d n : ℕ}
variable {e : I → Chart M d} {R : Set M} {P : Matrix (Fin (d+1)) (Fin n) ℂ} {g : I → Fin n → E d → ℂ}

/-- A nonzero logarithmic volume in one regular chart is nonzero in every
chart at the same point. The direction of transport avoids presupposing
a nonzero derivative determinant. -/
theorem RegularCharts.transfer_nonzero (rc : RegularCharts e R P g) (a b : I) (m : M)
    (hm : m∈R) (ma : m∈(e a).source) (mb : m∈(e b).source)
    (h : invariantForm P (g a) (e a m) axis ≠ 0) :
    invariantForm P (g b) (e b m) axis ≠ 0 := by
  let x := e a m
  let φ := (e b) ∘ (e a).symm
  have hx : x∈common (e a) (e b) R :=
    ⟨(e a).map_source ma,by simpa [x,(e a).left_inv ma] using mb,by simpa [x,(e a).left_inv ma] using hm⟩
  obtain ⟨dd,k,A,u,kill,hu,hg⟩ := rc.charts b a x hx
  have dp : DifferentiableAt ℂ φ x := rc.trans a b x hx
  have eg : invariantForm P (g a) x axis = invariantForm P (gauge A u (fun i => g b i ∘ φ)) x axis := by
    simp only [φ,invariantForm_apply,fun l => (hg l).eq_of_nhds, fun l => (hg l).fderiv_eq (𝕜:=ℂ)]
  intro zero
  apply h
  change invariantForm P (g a) x axis = 0
  rw [eg,invariantForm_gauge P A kill u _ x (fun l => (dd l).1.comp x dp) (fun l => (hu l).1)
    (fun l => (dd l).2) (fun l => (hu l).2),invariantForm_pullback _ _ _ _ _ (fun l=>(dd l).1) dp,top_form_change]
  simp [x,(e a).left_inv ma,zero]

theorem RegularCharts.transfer_eventually (rc : RegularCharts e R P g) (a b : I) (m : M)
    (hm : m∈R) (ma : m∈(e a).source) (mb : m∈(e b).source)
    (h : ∀ᶠ y in 𝓝 (e a m), invariantForm P (g a) y axis ≠ 0) :
    ∀ᶠ y in 𝓝 (e b m), invariantForm P (g b) y axis ≠ 0 := by
  have ct : ContinuousAt (e b).symm (e b m) := (e b).continuousAt_symm ((e b).map_source mb)
  have t : Tendsto (e b).symm (𝓝 (e b m)) (𝓝 m) := by simpa [(e b).left_inv mb] using ct.tendsto
  have ta := ((e a).continuousAt ma).tendsto.comp t
  filter_upwards [(e b).open_target.mem_nhds ((e b).map_source mb),t.eventually (rc.op.mem_nhds hm),
    t.eventually ((e a).open_source.mem_nhds ma),ta.eventually h] with y hy hyR hya hn
  simpa [(e b).right_inv hy] using rc.transfer_nonzero a b ((e b).symm y) hyR hya ((e b).map_target hy) hn

end EAC.ResultI.StrictCone.Atlas15
end
