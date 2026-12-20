module
public import SKMarkedSlopes

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

open SKPressureContact
variable {Γ β : ℝ} {F : Kern → ℝ} {K D : Kern}

def slopeGap (β : ℝ) (F : Kern → ℝ) (K J : Kern) (t : ℝ) : Set ℝ :=
  {x | ∃ D ∈ optimizerSet β F (K+t • J), ∃ Y ∈ optimizerSet β F (K+t • J),
    inner ℝ D J < x ∧ x < inner ℝ Y J}

def ambiguousAt (β : ℝ) (F : Kern → ℝ) (K J : Kern) :=
  {t : ℝ | (slopeGap β F K J t).Nonempty}

theorem gap_open (β : ℝ) (F : Kern → ℝ) (K J : Kern) (t : ℝ) :
    IsOpen (slopeGap β F K J t) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨D,d,Y,y,p,q⟩
  exact mem_of_superset (Ioo_mem_nhds p q) fun _ r => ⟨D,d,Y,y,r⟩

theorem ambiguity_countable (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) (K J : Kern) :
    (ambiguousAt β F K J).Countable := by
  have a : (ambiguousAt β F K J).PairwiseDisjoint (slopeGap β F K J) := by
    intro u _ v _ ne
    apply Set.disjoint_left.mpr
    rintro x ⟨A,a,B,b,l,r⟩ ⟨C,c,D,d,p,q⟩
    rcases lt_or_gt_of_ne ne with e|e
    · exact (r.trans_le (ordered_centers hg hb h b c e)).not_ge p.le
    exact (q.trans_le (ordered_centers hg hb h d a e)).not_ge l.le
  exact a.countable_of_isOpen (fun t _ => gap_open β F K J t) fun _ e => e

theorem regular_direction {J : Kern} {t : ℝ} (r : t ∉ ambiguousAt β F K J)
    (a : D ∈ optimizerSet β F (K+t • J)) {Y : Kern} (b : Y ∈ optimizerSet β F (K+t • J)) :
    inner ℝ D J = inner ℝ Y J := by
  by_contra e
  rcases lt_or_gt_of_ne e with l|l
  · obtain ⟨x,p,q⟩ := exists_between l
    exact r ⟨x,D,a,Y,b,p,q⟩
  obtain ⟨x,p,q⟩ := exists_between l
  exact r ⟨x,Y,b,D,a,p,q⟩

theorem small_regular (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (K J : Kern) {ε : ℝ} (he : 0 < ε) :
    ∃ t ∈ Ioo 0 ε, t ∉ ambiguousAt β F K J := by
  by_contra! q
  have a : Set.Ioo 0 ε ⊆ ambiguousAt β F K J := fun _ ht => q _ ht
  have b := (ambiguity_countable hg hb h K J).mono a
  have p := b.measure_zero (μ:=volume)
  rw [Real.volume_Ioo,sub_zero] at p
  exact (ENNReal.ofReal_pos.mpr he).ne' p

theorem regular_sequence (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (J : Kern) : ∃ (D : Kern) (u : ℕ → ℝ) (Y : ℕ → Kern),
      D ∈ optimizerSet β F 0 ∧ Tendsto u atTop (𝓝 0) ∧ Tendsto Y atTop (𝓝 D) ∧
      ∀ j, 0 < u j ∧ Y j ∈ optimizerSet β F (u j • J) ∧ u j ∉ ambiguousAt β F 0 J := by
  choose t a r using fun j : ℕ => small_regular hg hb h 0 J (by positivity : 0 < 1/((j:ℝ)+1))
  have l : Tendsto t atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    (fun j => (a j).1.le) (fun j => (a j).2.le)
  choose v q using fun j => all_marks_attain hg hb h (t j • J)
  have c : Tendsto (fun j => t j • J) atTop (𝓝 0) := by simpa using l.smul_const J
  obtain ⟨D,φ,p,w,e⟩ := perturbed_subseq hg hb h c q
  exact ⟨D,t ∘ φ,v ∘ φ,e,l.comp p.tendsto_atTop,w,fun j => ⟨(a _).1,q _,r _⟩⟩

-- REPORTS
end SK
end
end
#check SK.gap_open
#print axioms SK.gap_open
#check SK.ambiguity_countable
#print axioms SK.ambiguity_countable
#check SK.regular_direction
#print axioms SK.regular_direction
#check SK.small_regular
#print axioms SK.small_regular
#check SK.regular_sequence
#print axioms SK.regular_sequence
