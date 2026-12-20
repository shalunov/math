module
public import SKOriginalWick

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {m n : ℕ} {β Γ : ℝ}

theorem pair_tame {P Q : Type} [MeasurableSpace P] [MeasurableSpace Q]
    {f : Q → ℝ} {r : P → Q} (t : Tame f) (h : Measurable r) :
    Tame (fun p => f (r p)) := by
  obtain ⟨a,C,u⟩ := t
  exact ⟨a.comp h,C,fun p => u (r p)⟩

theorem pair_mark_tame (β : ℝ) (K : Kern) (m n : ℕ) :
    Tame (pairMark (localMark (n:=m) β K) (localMark (n:=n) β K)) :=
  tame_add (pair_tame (local_tilt_tame β K m) measurable_fst)
    (pair_tame (local_tilt_tame β K n) measurable_snd)

theorem apart_tame (β : ℝ) (i : Bond m ⊕ Bond n) :
    Tame (pairField (siteLoad β) (siteLoad β) i) := by
  cases i with
  | inl i => exact pair_tame (r:=@Prod.fst (History m) (History n)) (f:=siteLoad β i) (site_tame β i) measurable_fst
  | inr i => exact pair_tame (r:=@Prod.snd (History m) (History n)) (f:=siteLoad β i) (site_tame β i) measurable_snd

theorem total_split (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (hm : 0 < m) (hn : 0 < n) :
    totalW Γ β K m + totalW Γ β K n =
      wickValue (freePair m n Γ β)
        (pairMark (localMark β K) (localMark β K)) (pairField (siteLoad β) (siteLoad β)) := by
  have := free_prob hg hb m
  have := free_prob hg hb n
  rw [total_wick hm,total_wick hn,freePair,wick_product (local_tilt_tame ..)
    (site_tame β) (local_tilt_tame ..) (site_tame β)]

theorem total_join (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (hm : 0 < m) (hn : 0 < n) :
    totalW Γ β K (m+n) =
      wickValue (freePair m n Γ β) (pairMark (localMark β K) (localMark β K))
        (fun i p => together β p i) := by
  rw [total_rail (by omega : 0 < m+n) Γ hb,free_block_law hg hb,
    wick_push _ _ (railMark_m K (m+n)) (rails_m β) (stitch_m β)]
  simp_rw [mark_adds hb.le hm hn]
  rfl

theorem original_block_comparison (hg : 0 ≤ Γ) (hb : 0 < β) : BlockComparison Γ β := by
  intro K m n hm hn
  have := pair_prob hg hb m n
  rw [total_split hg hb K hm hn,total_join hg hb K hm hn]
  apply wick_compare (pair_mark_tame β K m n) (apart_tame β) (together_tame β)
  intro p q
  have e (i : Bond m ⊕ Bond n) (x : Duo m n) :
      pairField (siteLoad β) (siteLoad β) i x = apart β x i := by cases i <;> rfl
  simp_rw [e]
  exact joint_le hb.le hm hn p q

theorem original_corrected_limit (hg : 0 ≤ Γ) (hb : 0 < β) :
    ∃ F, CorrectedLimit Γ β F :=
  corrected_existence hg hb (original_block_comparison hg hb)

-- REPORTS
end SK
end
end
#check SK.pair_tame
#print axioms SK.pair_tame
#check SK.pair_mark_tame
#print axioms SK.pair_mark_tame
#check SK.apart_tame
#print axioms SK.apart_tame
#check SK.total_split
#print axioms SK.total_split
#check SK.total_join
#print axioms SK.total_join
#check SK.original_block_comparison
#print axioms SK.original_block_comparison
#check SK.original_corrected_limit
#print axioms SK.original_corrected_limit
