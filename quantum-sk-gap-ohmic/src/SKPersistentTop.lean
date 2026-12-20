module
public import SKMatchedBath

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {K D : Kern}

theorem pressure_forces_support (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (h : physicalF Γ β (ringField β 1 D) < ringFree Γ β (ringField β 1 D)) :
    ∃ q ∈ scalarSupport Γ β D, 0 < q := by
  let X := ringField β 1 D
  let e := (ringFree Γ β X - physicalF Γ β X)/2
  have p : 0 < e := half_pos (sub_pos.mpr h)
  obtain ⟨q,δ,r,y,j,b,t⟩ := marked_obstruction hg hb
    (show (3/8:ℝ) ∈ Set.Ioo (1/4:ℝ) (1/2) by constructor <;> norm_num) p
  have eq : shiftedMark (β^2/4) 0 D = X := by simp [X,shiftedMark,ringField,circleScale]
  have a := t 0 (by simpa using b.le) D d
  dsimp only at a
  rw [eq] at a
  have v := a (by unfold e;linarith)
  refine ⟨q,Or.inr ⟨⟨y.1.le,y.2⟩,δ,j,?_⟩,y.1⟩
  intro η u
  apply (v.and_eventually (small_powers (show (3/8:ℝ) < 1/2 by norm_num) u)).mono
  rintro n ⟨⟨hn,c,z,hc,m,_,o⟩,s⟩
  apply o.le.trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro J w
  exact ⟨_,common_meas β (3/8) c z,fun x => (uniform_cost hn m β (3/8) c hc x).2.trans (s z m),w⟩

theorem zero_top_value (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) (h : bathTop Γ β D = 0) :
    physicalF Γ β (ringField β 1 D) = ringFree Γ β (ringField β 1 D) := by
  apply le_antisymm (contact_ring_upper hg hb _)
  by_contra! m
  obtain ⟨q,s,p⟩ := pressure_forces_support hg hb d m
  have w : BddAbove (scalarSupport Γ β D) := by
    refine ⟨1,?_⟩
    rintro y (rfl|⟨j,_⟩)
    · exact zero_le_one
    exact j.2
  exact p.not_ge ((le_csSup w s).trans_eq h)

theorem matched_test_lower (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (γ : ℝ)
    (m : ∀ e : ℝ, 0 < e → ∃ (n : ℕ) (a : ℕ → ℝ) (z : PowerDraw n), 0 < n ∧
      (∀ k, a k ∈ Set.Icc (1:ℝ) 2) ∧ z ∉ badPowers n ∧
      fixedGain Γ β X (commonTilt β γ a z) < physicalF Γ β X + e ∧
      testedFrequency Γ β X (commonTilt β γ a z) e ≤ e) :
    ringFree Γ β X ≤ physicalF Γ β X := by
  by_contra! w
  let δ := (ringFree Γ β X - physicalF Γ β X)/2
  have p : 0 < δ := half_pos (sub_pos.mpr w)
  obtain ⟨u,q,l⟩ := tested_floor hg hb p
  obtain ⟨n,a,z,hn,ha,b,v,t⟩ := m (min δ u) (lt_min p q)
  have r := l n hn X _ (draw_tame hn β γ ha b) (by
    apply le_trans _ (t.trans (min_le_right ..))
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro g y
    exact (min_le_right δ u).trans (show u ≤ rowTest Γ β X (markedBath Γ β X (commonTilt β γ a z) g) from y))
  unfold δ at *
  linarith [min_le_left ((ringFree Γ β X - physicalF Γ β X)/2) u]

-- REPORTS
end SK
end
end
#check SK.pressure_forces_support
#print axioms SK.pressure_forces_support
#check SK.zero_top_value
#print axioms SK.zero_top_value
#check SK.matched_test_lower
#print axioms SK.matched_test_lower
