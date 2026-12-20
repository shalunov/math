module
public import SKTiltedTail

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

open SKPressureContact
variable {Γ β : ℝ} {F : Kern → ℝ} {K D : Kern}

def optimizerSet (β : ℝ) (F : Kern → ℝ) (K : Kern) :=
  {D | contactValue β F K D = envelope β F K}

def farTrial (β : ℝ) (F : Kern → ℝ) (K : Kern) (ε : ℝ) :=
  {D : Kern | ∀ Y ∈ optimizerSet β F K, ε ≤ dist D Y}

theorem far_cut {ε r : ℝ} (hr : 0 < r) (u : 9*r < ε/2) (s : Finset Kern) (n : ℕ) :
    (Qblock β) ⁻¹' farTrial β F K ε ⊆
      onNet β r (s.filter (· ∈ farTrial β F K (ε/2))) n ∪ (onNet β r s n)ᶜ := by
  intro p hp
  by_cases m : p ∈ onNet β r s n
  · obtain ⟨D,d,x⟩ := m
    refine Or.inl ⟨D,Finset.mem_filter.mpr ⟨d,fun Y y => ?_⟩,x⟩
    have a := (hp Y y).trans (dist_triangle (Qblock β p) D Y)
    rw [dist_comm _ D,dist_eq_norm D (Qblock β p)] at a
    nlinarith
  exact Or.inr m

theorem marked_tube (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (K : Kern) (ε : ℝ) (he : 0 < ε) :
    ∃ (δ C : ℝ) (B : ∀ n, Set (Sample n)), 0 < δ ∧ 0 < C ∧ SmallEvent disorder B ∧
      ∀ᶠ n in atTop, ∀ g ∉ B n,
      (tiltedPathLaw Γ β K g).real (Qblock β ⁻¹' farTrial β F K ε) ≤ C * Real.exp (-(n*δ)) := by
  obtain ⟨δ,hd,v⟩ := away_gap hg hb h K (half_pos he)
  have e : ∀ᶠ r in 𝓝 (0:ℝ), β^2/4*(9*r)^2 < δ ∧ 9*r < ε/2 := by
    have a : Continuous (fun r : ℝ => β^2/4*(9*r)^2) := by fun_prop
    have b : Continuous (fun r : ℝ => 9*r) := by fun_prop
    exact (a.continuousAt.eventually (gt_mem_nhds (by simpa using hd))).and
      (b.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos he)))
  obtain ⟨r,hr,p⟩ := (eventually_mem_nhdsWithin.and
    (e.filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0)))).exists
  obtain ⟨s,A,ha,q⟩ := tilted_net hg hb K (show 0 < r from hr) hd
  let t := s.filter (· ∈ farTrial β F K (ε/2))
  obtain ⟨B,z,hB⟩ := distant_cells hg hb h K t hd p.1.le
    (fun D d => v D (Finset.mem_filter.mp d).2)
  refine ⟨δ,t.card + A,B,hd,by positivity,z,?_⟩
  filter_upwards [hB,eventually_gt_atTop 0] with n l hn
  intro g b
  have := tilted_prob hg hb K g
  rw [add_mul]
  exact (measureReal_mono (far_cut hr p.2 s n) (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (l g b) (q n hn g)))

theorem contact_iff_dual (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) (K D : Kern) :
    D ∈ optimizerSet β F K ↔
      ∃ z : effDom F, z.val = D ∧ dual (effDom F) (conj F) K (β^2/4) z = envelope β F K := by
  constructor
  · exact fun e => (physical_dual_contact hg hb h (D:=D) (K:=K) e).1
  rintro ⟨z,rfl,e⟩
  exact (dual_contact_back hg hb h z e).1

theorem marked_pressure_contact (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) :
    let F := physicalF Γ β
    let P := envelope β F K
    CorrectedLimit Γ β F ∧ Tendsto (fun n => physicalPressure n Γ β K) atTop (𝓝 P) ∧
    IsGreatest (positiveTrial β F K '' {U | positiveClock U}) P ∧
    IsGreatest (Set.range (dual (effDom F) (conj F) K (β^2/4))) P ∧
    IsCompact (optimizerSet β F K) ∧
    (∀ D, D ∈ optimizerSet β F K ↔
      ∃ z : effDom F, z.val = D ∧ dual (effDom F) (conj F) K (β^2/4) z = P) ∧
    (∀ z : effDom F, dual (effDom F) (conj F) K (β^2/4) z = P →
      positiveClock z.val ∧
      contactValue β F K z.val = P ∧
      F (shiftedMark (β^2/4) K z.val) + conj F z =
        inner ℝ (shiftedMark (β^2/4) K z.val) z.val ∧
      HasFDerivAt F (InnerProductSpace.toDual ℝ Kern z.val) (shiftedMark (β^2/4) K z.val)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ (δ C : ℝ) (B : ∀ n, Set (Sample n)),
      0 < δ ∧ 0 < C ∧ SmallEvent disorder B ∧ ∀ᶠ n in atTop, ∀ g ∉ B n,
      (tiltedPathLaw Γ β K g).real (Qblock β ⁻¹' farTrial β F K ε) ≤ C * Real.exp (-(n*δ)) := by
  have h := physicalF_exact hg hb
  obtain ⟨D,e⟩ := all_marks_attain hg hb h K
  obtain ⟨z,_,d⟩ := (physical_dual_contact hg hb h e).1
  refine ⟨h,marked_pressure_limit hg hb h K,cone_max hg hb h K,
    ⟨⟨z,d⟩,(physical_dual_sup hg hb h K).1⟩,contact_compact hg hb h K,
    contact_iff_dual hg hb h K,?_,marked_tube hg hb h K⟩
  intro y u
  obtain ⟨a,b⟩ := dual_contact_back hg hb h y u
  exact ⟨effective_positive hg hb h y,a,b,contact_derivative hg hb h a⟩

-- REPORTS
end SK
end
end
#check SK.far_cut
#print axioms SK.far_cut
#check SK.marked_tube
#print axioms SK.marked_tube
#check SK.contact_iff_dual
#print axioms SK.contact_iff_dual
#check SK.marked_pressure_contact
#print axioms SK.marked_pressure_contact
