module

public import Minkowski50.FlagPicks

@[expose] public section

open Real Filter Topology Finset Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Flags
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*}

open scoped Classical
set_option linter.unusedSectionVars false
variable {d k : ℕ}

variable (A : Blocker ι E d) (U : Finset ι)

def a (i : ι) (x : E) : ℝ := if (A.cut i)ᶜ.Nonempty then infDist x (A.cut i)ᶜ else 1

lemma a_nonneg (i : ι) (x : E) : 0 ≤ a A i x := by
  unfold a
  split
  · exact infDist_nonneg
  · exact zero_le_one

lemma a_pos (i : ι) (x : E) : 0 < a A i x ↔ x ∈ A.cut i := by
  unfold a
  split
  next hh => simpa using ((A.opened i).isClosed_compl.notMem_iff_infDist_pos
    (x:=x) hh).symm
  next hh =>
    have hm : x ∈ A.cut i := by by_contra h; exact hh ⟨x,h⟩
    simp [hm]

lemma a_cont (i : ι) : Continuous (a A i) := by
  unfold a
  by_cases h : (A.cut i)ᶜ.Nonempty
  · simp only [if_pos h]; exact continuous_infDist_pt _
  · simp only [if_neg h]; exact continuous_const

def weight (s : Finset ι) (x : E) : ℝ :=
    (∏ i ∈ s, a A i x) * (∏ i ∈ s, ∏ j ∈ U \ s, max 0 (a A i x - a A j x))

lemma weight_nn (s : Finset ι) (x : E) : 0 ≤ weight A U s x :=
  mul_nonneg (prod_nonneg (fun i _ => a_nonneg A i x))
    (prod_nonneg (fun _ _ => prod_nonneg (fun _ _ => le_max_left _ _)))

lemma weight_cont (s : Finset ι) : Continuous (weight A U s) :=
  (continuous_finsetProd _ (fun i _ => a_cont A i)).mul
    (continuous_finsetProd _ (fun i _ => continuous_finsetProd _ (fun j _ =>
      continuous_const.max ((a_cont A i).sub (a_cont A j)))))

lemma weight_iff (s : Finset ι) (x : E) :
    0 < weight A U s x ↔ active A s x ∧ ∀ i ∈ s, ∀ j ∈ U \ s, a A j x < a A i x := by
  unfold weight
  constructor
  · intro h
    constructor
    · intro i hi
      rw [← a_pos]
      by_contra! hm
      have hz := Finset.prod_eq_zero (f:=fun i => a A i x) hi (hm.antisymm (a_nonneg _ _ _))
      rw [hz,zero_mul] at h; exact lt_irrefl _ h
    · intro i hi j hj
      by_contra! hm
      have hz := Finset.prod_eq_zero (f:=fun j => max 0 (a A i x - a A j x))
        hj (max_eq_left (sub_nonpos.mpr hm))
      rw [Finset.prod_eq_zero (f:=fun i => ∏ j ∈ U \ s, max 0 (a A i x - a A j x)) hi hz,mul_zero] at h; exact lt_irrefl _ h
  · rintro ⟨hs,hh⟩
    exact mul_pos (prod_pos (fun i hi => (a_pos A i x).mpr (hs i hi)))
      (prod_pos (fun i hi => prod_pos (fun j hj => lt_max_of_lt_right (sub_pos.mpr (hh i hi j hj)))))

def faces (U : Finset ι) := U.powerset.erase ∅

def live (x : E) := (faces U).filter (fun s => 0 < weight A U s x)

lemma live_iff (s : Finset ι) (x : E) :
    s ∈ live A U x ↔ s.Nonempty ∧ s ⊆ U ∧ active A s x ∧
      ∀ i ∈ s, ∀ j ∈ U \ s, a A j x < a A i x := by
  simp [live,faces,weight_iff, Finset.nonempty_iff_ne_empty,and_assoc]

lemma live_nonempty {x : E} (h : ∃ i ∈ U, x ∈ A.cut i) : (live A U x).Nonempty := by
  obtain ⟨i,hi,hx⟩ := h
  let s := U.filter (fun j => x ∈ A.cut j)
  refine ⟨s,(live_iff A U s x).mpr ⟨⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩⟩,
    Finset.filter_subset _ _,fun j hj => (Finset.mem_filter.mp hj).2,?_⟩⟩
  intro j hj l hl
  have hp := (a_pos A j x).mpr (Finset.mem_filter.mp hj).2
  obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hl
  exact lt_of_le_of_lt (not_lt.mp (fun h => hn (Finset.mem_filter.mpr ⟨hu,(a_pos A l x).mp h⟩))) hp

lemma live_inj (x : E) : Set.InjOn Finset.card (live A U x : Set (Finset ι)) := by
  intro s hs t ht he
  obtain ⟨_,hsu,_,hs'⟩ := (live_iff A U s x).mp hs
  obtain ⟨_,htu,_,ht'⟩ := (live_iff A U t x).mp ht
  by_contra hn
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp (mt (fun h : s ⊆ t =>
    Finset.eq_of_subset_of_card_le h he.ge) hn)
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp (mt (fun h : t ⊆ s =>
    (Finset.eq_of_subset_of_card_le h he.le).symm) hn)
  exact lt_asymm (hs' i hi j (Finset.mem_sdiff.mpr ⟨htu hj,hj'⟩))
    (ht' j hj i (Finset.mem_sdiff.mpr ⟨hsu hi,hi'⟩))

end Inhomogeneous.Flags
end
