import IUMarkedExhaustionPi03Stock
import Mathlib.Analysis.SpecificLimits.Basic
namespace InvariantsUniversality.MarkedFreeze.Submeasure
open Set Filter Function Topology TopologicalSpace
open scoped Classical Topology BigOperators
noncomputable section

structure RawSubmeasure where
  mass : Set ℕ→ENNReal
  empty : mass ∅=0
  mono : ∀ ⦃s t⦄,s⊆t→mass s≤mass t
  subadd : ∀ s t,mass (s∪t)≤mass s+mass t
  lower : ∀ (s : Set ℕ) (c : ENNReal),(∀ n : ℕ,mass (s∩Iio n)≤c)→mass s≤c
namespace RawSubmeasure
variable (P : RawSubmeasure)
def Exh (s : Set ℕ) : Prop := ∀ ε : ℝ,0<ε→∃ n : ℕ,P.mass (s∩Ici n)<ENNReal.ofReal ε
def cap (s : Set ℕ) : ℝ := (min (P.mass s) 1).toReal
theorem cap_mono {s t : Set ℕ} (h : s⊆t) : P.cap s≤P.cap t :=
  ENNReal.toReal_mono ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
    (min_le_min_right _ (P.mono h))
theorem cap_nonneg (s : Set ℕ) : 0≤P.cap s := ENNReal.toReal_nonneg
theorem cap_empty : P.cap ∅=0 := by simp [cap,P.empty]

theorem cap_subadd (s t : Set ℕ) : P.cap (s∪t)≤P.cap s+P.cap t := by
  have h (s : Set ℕ) : min (P.mass s) 1 ≠ ⊤ :=
    ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  unfold cap
  rw [←ENNReal.toReal_add (h s) (h t)]
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h s,h t⟩)
  by_cases hs : P.mass s ≤ 1
  · by_cases ht : P.mass t ≤ 1
    · rw [min_eq_left hs,min_eq_left ht]
      exact (min_le_left _ _).trans (P.subadd s t)
    · rw [min_eq_right (not_le.mp ht).le]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left bot_le)
  · rw [min_eq_right (not_le.mp hs).le]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right bot_le)

theorem cap_lower (s : Set ℕ) (c : ℝ) (h : ∀ n : ℕ, P.cap (s∩Iio n)≤c) :
    P.cap s≤c := by
  by_contra! hh
  have hc0 : 0≤c := (P.cap_nonneg _).trans (h 0)
  have hc1 : c<1 := hh.trans_le (by
    unfold cap
    simpa using ENNReal.toReal_mono ENNReal.one_lt_top.ne (min_le_right (P.mass s) 1))
  have hb : ∀ n : ℕ, P.mass (s∩Iio n) ≤ ENNReal.ofReal c := by
    intro n
    have hn := h n
    have H : min (P.mass (s∩Iio n)) 1 ≤ ENNReal.ofReal c := by
      have he := ENNReal.ofReal_le_ofReal hn
      rwa [cap,ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne] at he
    have hc' : ENNReal.ofReal c<1 := ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hc1
    exact (min_le_iff.mp H).resolve_right (not_le.mpr hc')
  have hs := P.lower s (ENNReal.ofReal c) hb
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_left (P.mass s) 1).trans hs)
  exact not_le.mpr hh (by rwa [ENNReal.toReal_ofReal hc0] at he)

theorem cap_exh (s : Set ℕ) :
    P.Exh s ↔ ∀ ε : ℝ,0<ε→∃ n : ℕ,P.cap (s∩Ici n)<ε := by
  constructor
  · intro h ε hε
    obtain ⟨n,hn⟩ := h ε hε
    exact ⟨n,(ENNReal.lt_ofReal_iff_toReal_lt
      ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne).mp ((min_le_left _ _).trans_lt hn)⟩
  · intro h ε hε
    obtain ⟨n,hn⟩ := h (min ε 1) (lt_min hε zero_lt_one)
    have hc := (ENNReal.lt_ofReal_iff_toReal_lt
      ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne).mpr hn
    have he : ENNReal.ofReal (min ε 1) ≤ 1 :=
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (min_le_right ε 1)
    have hf : ENNReal.ofReal (min ε 1) ≤ ENNReal.ofReal ε :=
      ENNReal.ofReal_le_ofReal (min_le_left ε 1)
    exact ⟨n,(min_lt_iff.mp hc).resolve_right (not_lt.mpr he) |>.trans_le hf⟩
end RawSubmeasure

def atomWeight (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem summable_atomWeight : Summable atomWeight :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

def atomTerm (s : Set ℕ) (n : ℕ) : ℝ := if n∈s then atomWeight n else 0
def atomMass (s : Set ℕ) : ℝ := ∑' n,atomTerm s n

theorem atomWeight_nonneg (n : ℕ) : 0≤atomWeight n := by unfold atomWeight; positivity
theorem atomTerm_nonneg (s : Set ℕ) (n : ℕ) : 0≤atomTerm s n := by
  unfold atomTerm
  split <;> first | exact atomWeight_nonneg _ | exact le_rfl

theorem summable_atomTerm (s : Set ℕ) : Summable (atomTerm s) :=
  Summable.of_nonneg_of_le (atomTerm_nonneg s)
    (fun n=>by unfold atomTerm; split <;> first | exact le_rfl | exact atomWeight_nonneg _) summable_atomWeight

theorem atomMass_nonneg (s : Set ℕ) : 0≤atomMass s := tsum_nonneg (atomTerm_nonneg s)
theorem atomMass_empty : atomMass ∅=0 := by simp [atomMass,atomTerm]

theorem atomMass_mono {s t : Set ℕ} (h : s⊆t) : atomMass s≤atomMass t := by
  apply Summable.tsum_le_tsum _ (summable_atomTerm s) (summable_atomTerm t)
  intro i
  by_cases hi : i∈s
  · simp [atomTerm,hi,h hi]
  · simpa only [atomTerm,ite_eq_right hi] using atomTerm_nonneg t i

theorem atomMass_subadd (s t : Set ℕ) : atomMass (s∪t)≤atomMass s+atomMass t := by
  unfold atomMass
  rw [←(summable_atomTerm s).tsum_add (summable_atomTerm t)]
  refine Summable.tsum_le_tsum ?_ (summable_atomTerm (s∪t)) ((summable_atomTerm s).add (summable_atomTerm t))
  intro i
  by_cases hs : i∈s <;> by_cases ht : i∈t <;>
    simp [atomTerm,hs,ht,atomWeight_nonneg]

theorem atomMass_singleton (i : ℕ) : atomMass {i}=atomWeight i := by
  unfold atomMass
  rw [tsum_eq_sum (s:={i}) (fun j hj=>by
    have ne : j≠i := by simpa using hj
    simp [atomTerm,ne])]
  simp [atomTerm]

theorem atomMass_prefix (s : Set ℕ) (n : ℕ) :
    atomMass (s∩Iio n) = ∑ j∈Finset.range n,atomTerm s j := by
  unfold atomMass
  rw [tsum_eq_sum (s:=Finset.range n) (fun j hj=>by
    simp [atomTerm,show ¬j<n from fun h=>hj (Finset.mem_range.mpr h)])]
  refine Finset.sum_congr rfl fun j hj=>?_ 
  simp [atomTerm,Finset.mem_range.mp hj]

theorem atomMass_lower (s : Set ℕ) (c : ℝ) (h : ∀ n : ℕ, atomMass (s∩Iio n)≤c) :
    atomMass s≤c := by
  apply le_of_tendsto ((summable_atomTerm s).hasSum.tendsto_sum_nat)
  exact Eventually.of_forall fun n=>(atomMass_prefix s n) ▸ h n

theorem atomMass_tail_limit : Tendsto (fun n : ℕ=>atomMass (Ici n)) atTop (𝓝 0) := by
  have h := ((summable_atomTerm univ).hasSum.tendsto_sum_nat).const_sub (atomMass univ)
  change Tendsto (fun n=>atomMass univ - ∑ i∈Finset.range n,atomTerm univ i) atTop
    (𝓝 (atomMass univ-atomMass univ)) at h
  rw [sub_self] at h
  have he (n : ℕ) : atomMass (Ici n)= atomMass univ - ∑ j∈Finset.range n,atomTerm univ j := by
    have hsum := (summable_atomTerm univ).sum_add_tsum_nat_add n
    have hh := (summable_atomTerm (Ici n)).sum_add_tsum_nat_add n
    have Hz : ∑ j∈Finset.range n,atomTerm (Ici n) j=0 := Finset.sum_eq_zero (fun j hj=>
      by simp [atomTerm,not_le.mpr (Finset.mem_range.mp hj)])
    have hV (m : ℕ) : atomTerm (Ici n) (m+n)=atomTerm univ (m+n) := by
      simp [atomTerm]
    rw [Hz,zero_add] at hh
    simp_rw [hV] at hh
    unfold atomMass
    linarith
  simpa only [he] using h

def regularize (P : RawSubmeasure) : ExhaustionMass where
  mass s := P.cap s+atomMass s
  nonneg s := add_nonneg (P.cap_nonneg s) (atomMass_nonneg s)
  empty := by rw [P.cap_empty,atomMass_empty,add_zero]
  mono := fun {_ _} h=>add_le_add (P.cap_mono h) (atomMass_mono h)
  subadd s t := by
    have h₁ := P.cap_subadd s t
    have h₂ := atomMass_subadd s t
    linarith
  positive i := by
    rw [atomMass_singleton]
    have hp : 0<atomWeight i := by unfold atomWeight; positivity
    exact add_pos_of_nonneg_of_pos (P.cap_nonneg _) hp
  lower s c h := by
    by_contra! hn
    let e := (P.cap s+atomMass s-c)/3
    have hp : 0<e := by dsimp [e]; linarith
    have ha : ∃ n : ℕ,P.cap s-e<P.cap (s∩Iio n) := by
      by_contra! hs
      have := P.cap_lower s (P.cap s-e) hs
      linarith
    have hb : ∃ m : ℕ,atomMass s-e<atomMass (s∩Iio m) := by
      by_contra! hs
      have := atomMass_lower s (atomMass s-e) hs
      linarith
    obtain ⟨n,hn'⟩ := ha
    obtain ⟨m,hm'⟩ := hb
    have hl₁ := P.cap_mono (inter_subset_inter_right s (Iio_subset_Iio (le_max_left n m)))
    have hl₂ := atomMass_mono (inter_subset_inter_right s (Iio_subset_Iio (le_max_right n m)))
    have hv := h (max n m)
    dsimp [e] at hn' hm'
    linarith

theorem regularize_preserves_exh (P : RawSubmeasure) (s : Set ℕ) :
    (regularize P).Exh s ↔ P.Exh s := by
  rw [P.cap_exh]
  constructor
  · intro h ε hε
    obtain ⟨n,hn⟩ := h ε hε
    exact ⟨n,(le_add_of_nonneg_right (atomMass_nonneg _)).trans_lt hn⟩
  · intro h ε hε
    obtain ⟨n,hn⟩ := h (ε/2) (by linarith)
    obtain ⟨m,hm⟩ := Metric.tendsto_atTop.mp atomMass_tail_limit (ε/2) (by linarith)
    refine ⟨max n m,?_⟩
    have ha := (P.cap_mono (inter_subset_inter_right s (Ici_subset_Ici.mpr (le_max_left n m)))).trans_lt hn
    have hb := (atomMass_mono (inter_subset_right : s∩Ici (max n m)⊆Ici (max n m)))
    have hc := hm (max n m) (le_max_right n m)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (atomMass_nonneg _)] at hc
    change P.cap (s∩Ici (max n m)) + atomMass (s∩Ici (max n m)) < ε
    linarith

end
end InvariantsUniversality.MarkedFreeze.Submeasure

#print axioms InvariantsUniversality.MarkedFreeze.Submeasure.regularize_preserves_exh
