module
public import Forms9
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Geo
open Local
variable {n p b : ℕ} {s : Fin p ↪ Fin n} {M Z : Set (Space n)}

/-- The parameter ball and isolating ball give an algebraic graph even
if the set cut out on the sheet is only log-definable. -/
theorem regular_component (hm : Form false (vars n) (fun x => x ∈ M))
    (hsec : ∀ x ∈ M, SectionAt s M x) (ho : RelOpen M Z) (v : Space n) :
    Regular (connectedComponentIn Z v) := by
  refine ⟨isPreconnected_connectedComponentIn,fun x hx => ?_⟩
  have hz := connectedComponentIn_subset Z v hx
  obtain ⟨f,ha,eq,hf,hinv⟩ := hsec x (ho.1 hz)
  let a := base s x
  obtain ⟨ε,he,hi⟩ := Metric.mem_nhds_iff.mp hinv
  have hft : Tendsto f (𝓝 a) (𝓝 x) := eq ▸ ha.continuousAt.tendsto
  have hfm : Tendsto f (𝓝 a) (𝓝[M] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hft,hf.mono (fun _ h => h.1)⟩
  have hall : ∀ᶠ u in 𝓝 a, AnalyticAt ℝ f u ∧ f u ∈ ball x ε ∧ f u ∈ Z ∧ base s (f u) = u := by
    filter_upwards [ha.eventually_analyticAt,hft (ball_mem_nhds x he),hfm (ho.2 x hz),hf]
      with u hu hb hz' hm'
    exact ⟨hu,hb,hz',hm'.2⟩
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp hall
  have han : AnalyticOnNhd ℝ f (ball a δ) := fun u hu => (hδ hu).1
  have hsub : f '' ball a δ ⊆ connectedComponentIn Z v := by
    rw [connectedComponentIn_eq hx]
    exact ((convex_ball a δ).isPreconnected.image f han.continuousOn).subset_connectedComponentIn
      ⟨a,mem_ball_self hd,eq⟩ (image_subset_iff.mpr (fun u hu => (hδ hu).2.2.1))
  refine ⟨p,ball a δ,f,isOpen_ball,?_,han,image_subset_iff.mp hsub,a,mem_ball_self hd,eq,?_⟩
  · apply (graph_alg hm s a x hd he).congr
    rintro ⟨u,y⟩
    change (u ∈ ball a δ ∧ (y ∈ ball x ε ∧ y ∈ M) ∧ base s y = u) ↔
      u ∈ ball a δ ∧ f u = y
    constructor
    · rintro ⟨hu,⟨hy,hm'⟩,rfl⟩
      exact ⟨hu,hi hy hm'⟩
    rintro ⟨hu,rfl⟩
    exact ⟨hu,⟨(hδ hu).2.1,ho.1 (hδ hu).2.2.1⟩,(hδ hu).2.2.2⟩
  intro W hW
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x he),
    mem_nhdsWithin_of_mem_nhds ((cont_base s).continuousAt hW)] with y hy hb hw
  exact ⟨_,hw,hi hb (ho.1 (connectedComponentIn_subset Z v hy))⟩

theorem regular_cover {C : Coeffs n p b} {r : Fin n → Fin b} {l : ℕ}
    (h : ConnectedCover (core Z (sheet C s r)) l) :
    ∃ W : Fin l → Set (Space n), (∀ i, W i ⊆ Z ∧ Regular (W i)) ∧
      ∀ x ∈ core Z (sheet C s r), ∃ i, x ∈ W i := by
  classical
  let T := core Z (sheet C s r)
  obtain ⟨P,hP,hcov⟩ := h
  have hh (i : Fin l) : ∃ W, (W ⊆ Z ∧ Regular W) ∧ P i ⊆ W := by
    by_cases he : (P i).Nonempty
    · obtain ⟨v,hv⟩ := he
      refine ⟨connectedComponentIn T v,⟨fun x hx => (connectedComponentIn_subset T v hx).1.1,
        regular_component (sheet_alg C s r) (fun _ h => sheet_section h) (core_open _ _) v⟩,?_⟩
      exact (hP i).2.subset_connectedComponentIn hv (hP i).1
    exact ⟨∅,⟨empty_subset _,regular_point subsingleton_empty⟩,(not_nonempty_iff_eq_empty.mp he).le⟩
  choose W hW hw using hh
  refine ⟨W,hW,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := hcov x hx
  exact ⟨i,hw i hi⟩
end EAC.ResultI.Count.HP.Geo
end
