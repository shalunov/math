module
public import SKEndpointRate

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

def scalarSupport (Γ β : ℝ) (D : Kern) :=
  insert (0 : ℝ) {q : ℝ | q ∈ Set.Icc 0 1 ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ η : ℝ, 0 < η → ∃ᶠ n in atTop, δ ≤ (bondLaw n).real
      {J | ∃ V : History n → ℝ, Measurable V ∧ (∀ p, |V p| ≤ n*η/4) ∧
        δ ≤ (perturbedPair Γ β (ringField β 1 D) (padBonds J) V).real (scalarEvent β q n)}}

def bathTop (Γ β : ℝ) (D : Kern) := sSup (scalarSupport Γ β D)

theorem persistent_cap (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) {q : ℝ}
    (a : q ∈ scalarSupport Γ β D) : positiveClock (D-q • probeMark hb 0) := by
  rcases a with rfl|⟨_,δ,p,s⟩
  · simpa using contact_positive hg hb d
  by_contra l
  obtain ⟨r,c,hr,hc,w⟩ := endpoint_rate hg hb d l
  have e := (volume_exp_zero hr 3).eventually (gt_mem_nhds p)
  have f := (volume_exp_zero hc 1).eventually (gt_mem_nhds p)
  obtain ⟨n,h,⟨b,u⟩,i,j⟩ := ((s r hr).and_eventually (w.and (e.and f))).exists
  change 1 * Real.exp (-(n*c)) < δ at j
  rw [one_mul] at j
  refine (not_lt_of_ge h) ((measureReal_mono ?_ (measure_ne_top _ _)).trans_lt (b.trans_lt j))
  rintro J ⟨V,t,z,v⟩
  by_contra m
  exact (not_lt_of_ge v) ((u J m V t z).trans_lt i)

theorem bath_top_cap (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) :
    bathTop Γ β D ∈ Set.Icc 0 1 ∧ positiveClock (D-bathTop Γ β D • probeMark hb 0) := by
  have a : (scalarSupport Γ β D).Nonempty := ⟨0,Or.inl rfl⟩
  have b : scalarSupport Γ β D ⊆ Set.Icc 0 1 := by
    rintro q (rfl|⟨i,_⟩)
    · exact ⟨le_rfl,zero_le_one⟩
    exact i
  have m := csSup_mem_closure a (bddAbove_Icc.mono b)
  refine ⟨closure_minimal b isClosed_Icc m,fun u v => ?_,fun u => ?_⟩
  · rw [inner_sub_right,inner_sub_right,(contact_positive hg hb d).1,real_inner_smul_right,
      real_inner_smul_right,static_projector,static_projector,mul_comm (∫ t,u t ∂clock)]
  have h : IsClosed {q : ℝ | 0 ≤ inner ℝ (clockRank u u) (D-q • probeMark hb 0)} :=
    isClosed_le continuous_const (by fun_prop)
  exact closure_minimal (fun q w => (persistent_cap hg hb d w).2 u) h m

-- REPORTS
end SK
end
end
#check SK.persistent_cap
#print axioms SK.persistent_cap
#check SK.bath_top_cap
#print axioms SK.bath_top_cap
