module
public import SKProbeFamily

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

open SKPressureContact
variable {Γ β ε : ℝ} {F : Kern → ℝ} {K D : Kern}

variable {J : ℕ → Kern}

theorem small_change (U : Set (ℕ → ℝ)) (o : IsOpen U) {x} (hx : x ∈ U)
    (k : ℕ) {s : Set ℝ} (z : s.Countable) :
    ∃ t, Function.update x k t ∈ U ∧ t ∉ s := by
  have c : Continuous (fun t => Function.update x k t) := continuous_const.update k continuous_id
  have l := o.preimage c
  have a := l.measure_pos volume ⟨x k,by simpa using hx⟩
  exact Set.not_subset.mp (show ¬ ((fun t => Function.update x k t) ⁻¹' U) ⊆ s
    from fun m => a.not_ge ((measure_mono m).trans_eq (z.measure_zero volume)))

theorem good_unsplit {A B : Kern} {t r : ℝ} (hr : 0 < r) (q : t ∉ ambiguousAt β F A B) :
    A + t • B ∉ splitCenters β F B r := by
  rintro ⟨D,d,Y,y,p⟩
  have v := regular_direction (K:=A) (J:=B) (t:=t) (D:=D) (Y:=Y) q d y
  exact (lt_add_of_pos_right _ hr).not_ge (p.trans_eq v.symm)

theorem avoid_split (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (K : Kern) (he : 0 < ε) (b : ∀ i, ‖J i‖ ≤ 1) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    Dense {x | K + multiMark ε J x ∉ splitCenters β F (J k) r} := by
  apply dense_iff_inter_open.mpr
  rintro U o ⟨x,hx⟩
  obtain ⟨A,e⟩ := multi_piece he b x k
  obtain ⟨t,u,q⟩ := small_change U o hx k ((ambiguity_countable hg hb h (K+A) (J k)).preimage
    (intensity_inj he k))
  refine ⟨Function.update x k t,u,?_⟩
  change K + multiMark ε J (Function.update x k t) ∉ splitCenters β F (J k) r
  rw [e t,← add_assoc]
  exact good_unsplit (A:=K+A) (B:=J k) (t:=intensity ε k t) hr q

theorem generic_family (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (K : Kern) (he : 0 < ε) (b : ∀ i, ‖J i‖ ≤ 1) :
    ∃ x : ℕ → ℝ, ∀ D ∈ optimizerSet β F (K + multiMark ε J x),
      ∀ Y ∈ optimizerSet β F (K + multiMark ε J x), ∀ k, inner ℝ D (J k) = inner ℝ Y (J k) := by
  let U (p : ℕ × ℕ) := {x | K + multiMark ε J x ∉ splitCenters β F (J p.1) (1/((p.2:ℝ)+1))}
  have o (p) : IsOpen (U p) :=
    (split_closed hg hb h _ _).isOpen_compl.preimage ((multi_cont he b).const_add K)
  have d (p) : Dense (U p) := avoid_split hg hb h K he b p.1 (by positivity)
  obtain ⟨x,a⟩ := (dense_iInter_of_isOpen o d).nonempty
  have v : ∀ D ∈ optimizerSet β F (K + multiMark ε J x),
      ∀ Y ∈ optimizerSet β F (K + multiMark ε J x), ∀ k, inner ℝ D (J k) ≤ inner ℝ Y (J k) := by
    intro D dd Y y k
    by_contra! gt
    obtain ⟨j,t⟩ := exists_nat_one_div_lt (sub_pos.mpr gt)
    exact (Set.mem_iInter.mp a (k,j)) ⟨Y,y,D,dd,by dsimp;linarith⟩
  exact ⟨x,fun D dd Y y k => le_antisymm (v D dd Y y k) (v Y y D dd k)⟩

-- REPORTS
end SK
end
end
#check SK.small_change
#print axioms SK.small_change
#check SK.good_unsplit
#print axioms SK.good_unsplit
#check SK.avoid_split
#print axioms SK.avoid_split
#check SK.generic_family
#print axioms SK.generic_family
