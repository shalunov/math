module
public import PrintedInformationInterval
public import Mathlib.Order.Prod.Lex.Basic
public import PrintedSeparableMetricKernels
import all PrintedThresholdUpperChannel
import all PrintedInformationInterval
public section
open MeasureTheory Set Filter Function ProbabilityTheory
open InvariantsAndUniversality.StatisticalExperiments InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section

section FiniteMaskOneSided
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

def maskOneSidedMarginal (r : Finset I→ℝ) (i : I) : ℝ :=
  ∑ A : Finset I, if i∈A then r A else 0

def maskOneSidedInversion (r : Finset I→ℝ) (i j : I) : ℝ :=
  ∑ A : Finset I, if i∉A ∧ j∈A then r A else 0

def maskOneSidedGap (p : I→ℝ) (A : Finset I) : ℝ :=
  if h : A.Nonempty then
    max 0 ((A.image p).min' (h.image p)-((Aᶜ.image p) ∪ {0}).max' (by simp))
  else 0

theorem maskOneSidedGap_nonneg (p : I→ℝ) (A : Finset I) :
    0≤maskOneSidedGap p A := by
  unfold maskOneSidedGap
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem maskCandidateRow_pivot [LinearOrder I] (p : I→ℝ) (A : Finset I) (hp : Antitone p)
    (hpn : ∀ i,0≤p i) (hPlus : A.Nonempty) (hMinus : Aᶜ.Nonempty) (hord : ∀ i∈A,∀ j∉A,i<j) :
    maskOneSidedGap p A=p (A.max' hPlus)-p (Aᶜ.min' hMinus) := by
  have hMin : (A.image p).min' (hPlus.image p)=p (A.max' hPlus) := by
    apply le_antisymm ((A.image p).min'_le _ (Finset.mem_image_of_mem _ (A.max'_mem hPlus)))
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp ((A.image p).min'_mem (hPlus.image p))
    rw [← he]
    exact hp (A.le_max' z hz)
  have hMax : ((Aᶜ.image p) ∪ {0}).max' (by simp)=max (p (Aᶜ.min' hMinus)) 0 := by
    apply le_antisymm
    · rcases Finset.mem_union.mp (((Aᶜ.image p) ∪ {0}).max'_mem (by simp)) with h|h
      · obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
        rw [← he]
        exact (hp (Aᶜ.min'_le z hz)).trans (le_max_left _ _)
      · rw [Finset.mem_singleton.mp h]
        exact le_max_right _ _
    · exact max_le (((Aᶜ.image p) ∪ {0}).le_max' _
        (Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Aᶜ.min'_mem hMinus)))))
        (((Aᶜ.image p) ∪ {0}).le_max' _ (by simp))
  have hi : A.max' hPlus<Aᶜ.min' hMinus := hord _ (A.max'_mem hPlus) _ (Finset.mem_compl.mp (Aᶜ.min'_mem hMinus))
  rw [maskOneSidedGap,dite_eq_left hPlus,hMin,hMax]
  rw [max_eq_left (hpn _), max_eq_right (sub_nonneg.mpr (hp hi.le))]

end FiniteMaskOneSided
section FiniteMaskDefectCharging
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I] [LinearOrder I]

def maskIsOrderPrefix (A : Finset I) : Prop :=
  ∀ i∈A,∀ j∉A,i<j

def maskInversionPairs (I : Type*) [Fintype I] [LinearOrder I] : Finset (I×I) :=
  Finset.univ.filter fun q=>q.1<q.2

omit [LinearOrder I] in
theorem maskOneSidedMarginal_nonneg (r : Finset I→ℝ)
    (hr : ∀ A,0≤r A) (i : I) : 0≤maskOneSidedMarginal r i :=
  Finset.sum_nonneg fun A _=>by split; exact hr _; exact le_rfl

omit [LinearOrder I] in
theorem maskOneSidedInversion_nonneg (r : Finset I→ℝ)
    (hr : ∀ A,0≤r A) (i j : I) : 0≤maskOneSidedInversion r i j :=
  Finset.sum_nonneg fun A _=>by split; exact hr _; exact le_rfl

omit [LinearOrder I] in
theorem maskOneSidedInversion_swap_identity (r : Finset I→ℝ) (i j : I) :
    maskOneSidedMarginal r i+maskOneSidedInversion r i j =
      maskOneSidedMarginal r j+maskOneSidedInversion r j i := by
  unfold maskOneSidedMarginal maskOneSidedInversion
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hi : i∈A <;> by_cases hj : j∈A <;> simp [hi,hj]

omit [LinearOrder I] in
theorem maskOneSidedGap_eq_full (r : Finset I→ℝ) (hr : ∀ A,0≤r A) (h : (Finset.univ : Finset I).Nonempty) :
    r Finset.univ≤maskOneSidedGap (maskOneSidedMarginal r) Finset.univ := by
  classical
  let p := maskOneSidedMarginal r
  rw [maskOneSidedGap,dite_eq_left h]
  have hzero : (((Finset.univ : Finset I)ᶜ.image p) ∪ {0}).max' (by simp)=0 := by simp
  change r Finset.univ≤max 0 (((Finset.univ : Finset I).image p).min' (h.image p)-
    (((Finset.univ : Finset I)ᶜ.image p) ∪ {0}).max' (by simp))
  rw [hzero,sub_zero]
  apply le_max_of_le_right
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp (((Finset.univ : Finset I).image p).min'_mem (h.image p))
  rw [← he]
  unfold p maskOneSidedMarginal
  exact (by simpa using (Finset.single_le_sum (s := (Finset.univ : Finset (Finset I)))
    (f := fun A=>if i∈A then r A else 0) (fun A _=>by split; exact hr _; exact le_rfl)
      (Finset.mem_univ (Finset.univ : Finset I))))

theorem maskNonprefix_total_bounded (r : Finset I→ℝ) (hr : ∀ A,0≤r A) :
    (∑ A∈Finset.univ.filter (fun A : Finset I=>¬maskIsOrderPrefix A),r A) ≤
      ∑ q∈maskInversionPairs I,maskOneSidedInversion r q.1 q.2 := by
  classical
  unfold maskOneSidedInversion
  rw [Finset.sum_comm]
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun A _=>?_ 
  by_cases h : maskIsOrderPrefix A
  · rw [ite_eq_right (not_not_intro h)]
    exact Finset.sum_nonneg fun q _=>by split; exact hr _; exact le_rfl
  · rw [ite_eq_left h]
    unfold maskIsOrderPrefix at h
    push Not at h
    obtain ⟨i,hi,j,hj,hij⟩ := h
    have hr' : (j,i)∈maskInversionPairs I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_ne hij (fun he=>hj (by change j=i at he; rwa [he]))⟩
    simpa [hi,hj] using (Finset.single_le_sum (s := maskInversionPairs I)
      (f := fun q=>if q.1∉A ∧ q.2∈A then r A else 0) (fun q _=>by split; exact hr _; exact le_rfl) hr')

omit [Fintype I] in
theorem maskOrderPrefix_boundary_inj (A B : Finset I) (hA : A.Nonempty) (hB : B.Nonempty)
    (ha : maskIsOrderPrefix A) (hb : maskIsOrderPrefix B) (he : A.max' hA=B.max' hB) : A=B := by
  ext i
  constructor
  · intro hi
    by_contra hn
    exact (not_lt_of_ge ((A.le_max' i hi).trans_eq he)) (hb _ (B.max'_mem hB) i hn)
  · intro hi
    by_contra hn
    exact (not_lt_of_ge ((B.le_max' i hi).trans_eq he.symm)) (ha _ (A.max'_mem hA) i hn)

theorem maskOrderPrefix_positive_excess (r : Finset I→ℝ) (hr : ∀ A,0≤r A)
    (hMono : Antitone (maskOneSidedMarginal r)) (A : Finset I)
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) (hor : maskIsOrderPrefix A) :
    max 0 (r A-maskOneSidedGap (maskOneSidedMarginal r) A) ≤
      maskOneSidedInversion r (A.max' hA) (Aᶜ.min' hAc) := by
  let i := A.max' hA
  let j := Aᶜ.min' hAc
  have hi : i∈A := A.max'_mem hA
  have hj : j∉A := Finset.mem_compl.mp (Aᶜ.min'_mem hAc)
  rw [maskCandidateRow_pivot _ _ hMono (maskOneSidedMarginal_nonneg r hr) hA hAc hor]
  change max 0 (r A-(maskOneSidedMarginal r i-maskOneSidedMarginal r j))≤maskOneSidedInversion r i j
  refine max_le (maskOneSidedInversion_nonneg r hr i j) ?_
  have h : r A≤maskOneSidedInversion r j i := by
    unfold maskOneSidedInversion
    simpa [hi,hj] using (Finset.single_le_sum (s := (Finset.univ : Finset (Finset I)))
      (f := fun B=>if j∉B ∧ i∈B then r B else 0) (fun B _=>by split; exact hr _; exact le_rfl)
        (Finset.mem_univ A))
  linarith [maskOneSidedInversion_swap_identity r i j]

#print axioms maskOrderPrefix_positive_excess
#print axioms maskNonprefix_total_bounded
end FiniteMaskDefectCharging

section FiniteMaskDefectSum
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I] [LinearOrder I]

theorem maskOrderPrefix_total_bounded (r : Finset I→ℝ) (hr : ∀ A,0≤r A)
    (hMono : Antitone (maskOneSidedMarginal r)) :
    (∑ A∈Finset.univ.filter (fun A : Finset I=>maskIsOrderPrefix A∧A.Nonempty),
      max 0 (r A-maskOneSidedGap (maskOneSidedMarginal r) A)) ≤
      ∑ q∈maskInversionPairs I,maskOneSidedInversion r q.1 q.2 := by
  classical
  let E (A : Finset I) := max 0 (r A-maskOneSidedGap (maskOneSidedMarginal r) A)
  let T := Finset.univ.filter (fun A : Finset I=>maskIsOrderPrefix A∧A.Nonempty)
  let C := T.filter (fun A=>Aᶜ.Nonempty)
  have hRestr : (∑ A∈T,E A)=∑ A∈C,E A := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro A hA hAn
    have ha : Aᶜ=∅ := Finset.not_nonempty_iff_eq_empty.mp
      (fun h=>hAn (Finset.mem_filter.mpr ⟨hA,h⟩))
    have hAeq : A=Finset.univ := by
      ext i
      refine ⟨fun _=>Finset.mem_univ _,fun _=>?_⟩
      by_contra h
      have hi : i∈Aᶜ := Finset.mem_compl.mpr h
      simp [ha] at hi
    have hne := (Finset.mem_filter.mp hA).2.2
    subst A
    exact max_eq_left (sub_nonpos.mpr (maskOneSidedGap_eq_full r hr hne))
  let hAp (A : C) := (Finset.mem_filter.mp (Finset.mem_filter.mp A.property).1).2.2
  let hAc (A : C) := (Finset.mem_filter.mp A.property).2
  let f (A : C) : I×I := (A.val.max' (hAp A),A.valᶜ.min' (hAc A))
  have hOrd (A : C) : maskIsOrderPrefix A.val :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp A.property).1).2.1
  have hf : Injective f := by
    intro A B h
    exact Subtype.ext (maskOrderPrefix_boundary_inj A.val B.val (hAp A) (hAp B)
      (hOrd A) (hOrd B) (congrArg Prod.fst h))
  have hMap (A : C) : f A∈maskInversionPairs I := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hOrd A _ (A.val.max'_mem (hAp A)) _
      (Finset.mem_compl.mp (A.valᶜ.min'_mem (hAc A)))⟩
  have hBound (A : C) : E A.val≤maskOneSidedInversion r (f A).1 (f A).2 :=
    maskOrderPrefix_positive_excess r hr hMono A.val (hAp A) (hAc A) (hOrd A)
  change (∑ A∈T,E A)≤_
  rw [hRestr,← Finset.sum_attach]
  apply (Finset.sum_le_sum (fun A _=>hBound A)).trans
  let K (q : I×I) := maskOneSidedInversion r q.1 q.2
  change (∑ i∈C.attach,K (f i))≤∑ q∈maskInversionPairs I,K q
  rw [← (Finset.sum_image (s := C.attach) (g := f) (f := K) hf.injOn)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hq
    exact hMap A
  · exact fun q _ _=>maskOneSidedInversion_nonneg r hr q.1 q.2

theorem mask_positive_excess_total_bounded (r : Finset I→ℝ) (hr : ∀ A,0≤r A)
    (hMono : Antitone (maskOneSidedMarginal r)) :
    (∑ A∈Finset.univ.filter (fun A : Finset I=>A.Nonempty),
      max 0 (r A-maskOneSidedGap (maskOneSidedMarginal r) A)) ≤
       2 * (∑ q∈maskInversionPairs I,maskOneSidedInversion r q.1 q.2) := by
  classical
  let S := Finset.univ.filter (fun A : Finset I=>A.Nonempty)
  let E (A : Finset I) := max 0 (r A-maskOneSidedGap (maskOneSidedMarginal r) A)
  have h₁ : (S.filter fun A=>maskIsOrderPrefix A)=
    Finset.univ.filter (fun A : Finset I=>maskIsOrderPrefix A∧A.Nonempty) := by
    ext A
    simp [S,and_comm]
  have h₂ : (∑ A∈S.filter (fun A=>¬maskIsOrderPrefix A),E A) ≤
      ∑ q∈maskInversionPairs I,maskOneSidedInversion r q.1 q.2 := by
    apply le_trans (Finset.sum_le_sum (fun A _=>max_le (hr A) (sub_le_self _ (maskOneSidedGap_nonneg _ _))))
    apply le_trans ?_ (maskNonprefix_total_bounded r hr)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro A hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hA).2⟩
    · exact fun A _ _=>hr A
  change (∑ A∈S,E A)≤_
  rw [← Finset.sum_filter_add_sum_filter_not (p := maskIsOrderPrefix),h₁,two_mul]
  exact add_le_add (maskOrderPrefix_total_bounded r hr hMono) h₂

#print axioms mask_positive_excess_total_bounded
end FiniteMaskDefectSum

section FiniteMaskOrderIndependent
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

def maskBothMarginal (r : Finset I→ℝ) (i j : I) : ℝ :=
  ∑ A : Finset I, if i∈A ∧ j∈A then r A else 0

def maskSymmetricDefect (r : Finset I→ℝ) (i j : I) : ℝ :=
  min (maskOneSidedMarginal r i) (maskOneSidedMarginal r j)-maskBothMarginal r i j

theorem maskBothMarginal_comm (r : Finset I→ℝ) (i j : I) :
    maskBothMarginal r i j=maskBothMarginal r j i := by simp [maskBothMarginal,and_comm]

theorem maskSymmetricDefect_comm (r : Finset I→ℝ) (i j : I) :
    maskSymmetricDefect r i j=maskSymmetricDefect r j i := by
  rw [maskSymmetricDefect,maskSymmetricDefect,min_comm,maskBothMarginal_comm]

theorem maskSymmetricDefect_diagonal (r : Finset I→ℝ) (i : I) : maskSymmetricDefect r i i=0 := by
  simp [maskSymmetricDefect,maskBothMarginal,maskOneSidedMarginal]

theorem maskSymmetricDefect_eq_inversion (r : Finset I→ℝ) (i j : I)
    (h : maskOneSidedMarginal r j≤maskOneSidedMarginal r i) :
    maskSymmetricDefect r i j=maskOneSidedInversion r i j := by
  rw [maskSymmetricDefect,min_eq_right h]
  apply sub_eq_of_eq_add
  unfold maskOneSidedMarginal maskBothMarginal maskOneSidedInversion
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _=>?_ 
  by_cases hi : i∈A <;> by_cases hj : j∈A <;> simp [hi,hj]

theorem maskSymmetricDefect_symmetric_total [LinearOrder I] (r : Finset I→ℝ) :
    2*(∑ q∈maskInversionPairs I,maskSymmetricDefect r q.1 q.2)=
      ∑ q : I×I,maskSymmetricDefect r q.1 q.2 := by
  classical
  let F (q : I×I) := maskSymmetricDefect r q.1 q.2
  let G := maskInversionPairs I
  let H := Finset.univ.filter fun q : I×I=>q.2<q.1
  have hDis : Disjoint G H := Finset.disjoint_left.mpr fun q hq hr=>
    ((Finset.mem_filter.mp hq).2.not_gt (Finset.mem_filter.mp hr).2)
  have hU (q : I×I) (hq : q∉G∪H) : F q=0 := by
    have he : q.1=q.2 := le_antisymm (le_of_not_gt fun h=>hq
      (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))) (le_of_not_gt fun h=>
      hq (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))))
    unfold F
    rw [he,maskSymmetricDefect_diagonal]
  have hImage : G.image Prod.swap=H := by
    ext q
    constructor
    · rintro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
    · intro h
      exact Finset.mem_image.mpr ⟨q.swap,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩,
        Prod.swap_swap _⟩
  have hSum : (∑ q∈G,F q)=∑ q∈H,F q := by
    rw [← hImage,Finset.sum_image Prod.swap_injective.injOn]
    exact Finset.sum_congr rfl fun q _=>maskSymmetricDefect_comm r q.1 q.2
  change 2*(∑ q∈G,F q)=∑ q : I×I,F q
  calc
    _=∑ q∈G,F q+∑ q∈H,F q := by rw [two_mul,← hSum]
    _=∑ q∈G∪H,F q := (Finset.sum_union hDis).symm
    _=_ := Finset.sum_subset (Finset.subset_univ _) (fun q _=>hU q)

theorem mask_positive_excess_total_unordered (r : Finset I→ℝ) (hr : ∀ A,0≤r A) :
    (∑ A∈Finset.univ.filter (fun A : Finset I=>A.Nonempty),
      max 0 (r A-maskOneSidedGap (maskOneSidedMarginal r) A)) ≤
      ∑ q : I×I,maskSymmetricDefect r q.1 q.2 := by
  let key (i : I) : (OrderDual ℝ) ×ₗ Fin (Fintype.card I) :=
    toLex (OrderDual.toDual (maskOneSidedMarginal r i),Fintype.equivFin I i)
  have key_inj : Injective key := fun i j h=>
    (Fintype.equivFin I).injective (congrArg (fun p=> (ofLex p).2) h)
  let _ : LinearOrder I := LinearOrder.lift' key key_inj
  have hMono : Antitone (maskOneSidedMarginal r) := by
    intro i j hj
    change key i≤key j at hj
    rw [Prod.Lex.toLex_le_toLex] at hj
    rcases hj with h|⟨h,_⟩
    · exact h.le
    · exact le_of_eq h.symm
  apply (mask_positive_excess_total_bounded r hr hMono).trans_eq
  rw [← maskSymmetricDefect_symmetric_total r]
  congr 1
  refine Finset.sum_congr rfl fun q hq=>?_ 
  exact (maskSymmetricDefect_eq_inversion r q.1 q.2
    (hMono ((Finset.mem_filter.mp hq).2).le)).symm

#print axioms mask_positive_excess_total_unordered
end FiniteMaskOrderIndependent

section ThresholdGapUniformIdentity
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

def thresholdMaskOfReal (p : I→ℝ) (t : ℝ) : Finset I :=
  Finset.univ.filter (fun i=>t<p i)

theorem thresholdMaskOfReal_measurable (p : I→ℝ) :
    Measurable (thresholdMaskOfReal p) := by
  apply measurable_to_countable'
  intro A
  have h : {t | thresholdMaskOfReal p t=A} =
      (⋂ i∈A,{t | t<p i}) ∩ ⋂ j∈Aᶜ,{t | p j≤t} := by
    ext t
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
    constructor
    · intro ht
      refine ⟨fun i hi=>?_ ,fun j hj=>?_⟩
      · have hm : i∈thresholdMaskOfReal p t := ht.symm ▸ hi
        exact (Finset.mem_filter.mp hm).2
      · apply le_of_not_gt
        intro hlt
        exact (Finset.mem_compl.mp hj) (ht ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩)
    · rintro ⟨hA,hB⟩
      ext i
      simp only [thresholdMaskOfReal,Finset.mem_filter,Finset.mem_univ,true_and]
      refine ⟨fun hi=>?_,hA i⟩
      by_contra hn
      exact (hB _ (Finset.mem_compl.mpr hn)).not_gt hi
  change MeasurableSet {t | thresholdMaskOfReal p t=A}
  rw [h]
  exact (MeasurableSet.iInter fun i=>MeasurableSet.iInter fun _=>isOpen_Iio.measurableSet).inter
    (MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>isClosed_Ici.measurableSet)

theorem thresholdMaskOfReal_point_mass (p : I→ℝ) (hp : ∀ i,p i∈Icc (0:ℝ) 1)
    (A : Finset I) (hA : A.Nonempty) :
    thresholdUniform {t | thresholdMaskOfReal p t=A}=ENNReal.ofReal (maskOneSidedGap p A) := by
  classical
  let lo := ((Aᶜ.image p) ∪ {0}).max' (by simp)
  let hi := (A.image p).min' (hA.image p)
  have hlo : 0≤lo := ((Aᶜ.image p) ∪ {0}).le_max' _ (by simp)
  have hhi : hi≤1 := by
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp ((A.image p).min'_mem (hA.image p))
    change (A.image p).min' (hA.image p)≤1
    rw [← he]
    exact (hp i).2
  let E := {t | thresholdMaskOfReal p t=A}
  have hE : MeasurableSet E := (thresholdMaskOfReal_measurable p) (measurableSet_singleton A)
  have hEq : E ∩ Ico (0:ℝ) 1=Ico lo hi := by
    ext t
    simp only [mem_inter_iff,mem_Ico]
    constructor
    · rintro ⟨h,ht₀,_⟩
      have hLo : lo≤t := by
        rcases Finset.mem_union.mp (((Aᶜ.image p) ∪ {0}).max'_mem (by simp)) with hm|hm
        · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
          apply le_of_not_gt
          intro ht
          have hmem : j∈thresholdMaskOfReal p t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm ▸ ht⟩
          exact (Finset.mem_compl.mp hj) (h ▸ hmem)
        · change ((Aᶜ.image p) ∪ {0}).max' (by simp)≤t
          rwa [Finset.mem_singleton.mp hm]
      have hHi : t<hi := by
        obtain ⟨i,hi',he⟩ := Finset.mem_image.mp ((A.image p).min'_mem (hA.image p))
        change t<(A.image p).min' (hA.image p)
        rw [← he]
        have hm : i∈thresholdMaskOfReal p t := h.symm ▸ hi'
        exact (Finset.mem_filter.mp hm).2
      exact ⟨hLo,hHi⟩
    · rintro ⟨h₁,h₂⟩
      refine ⟨?_,hlo.trans h₁,h₂.trans_le hhi⟩
      ext i
      simp only [thresholdMaskOfReal,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro ht
        by_contra hn
        have he : p i≤lo := ((Aᶜ.image p) ∪ {0}).le_max' _
          (Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hn))))
        exact ht.not_ge (he.trans h₁)
      · intro hm
        exact h₂.trans_le ((A.image p).min'_le _ (Finset.mem_image_of_mem _ hm))
  rw [thresholdUniform,Measure.restrict_apply hE,hEq,Real.volume_Ico,maskOneSidedGap,dite_eq_left hA]
  change ENNReal.ofReal (hi-lo)=ENNReal.ofReal (max 0 (hi-lo))
  simp

#print axioms thresholdMaskOfReal_point_mass
end ThresholdGapUniformIdentity

section ThresholdGapMoments
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem thresholdMaskOfReal_survival (p : I→ℝ) (hp : ∀ i,p i∈Icc (0:ℝ) 1)
    (B : Finset I) (hB : B.Nonempty) :
    ∑ A∈Finset.univ.filter (fun A : Finset I=>B⊆A),
      ENNReal.ofReal (maskOneSidedGap p A)=ENNReal.ofReal ((B.image p).min' (hB.image p)) := by
  classical
  let μ := thresholdUniform.map (thresholdMaskOfReal p)
  let E := {A : Finset I | B⊆A}
  let F := Finset.univ.filter (fun A : Finset I=>B⊆A)
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have hUnion : E=⋃ A∈F,{A} := by
    ext A
    simp [E,F]
  have hr : μ E = ∑ A∈F,μ {A} := by
    rw [hUnion,measure_biUnion_finset]
    · intro A _ C _ hn
      exact Set.disjoint_singleton.mpr hn
    · exact fun _ _=>measurableSet_singleton _
  have hAtom (A : Finset I) (ha : A∈F) :
      μ {A}=ENNReal.ofReal (maskOneSidedGap p A) := by
    rw [Measure.map_apply (thresholdMaskOfReal_measurable p) (measurableSet_singleton _)]
    change thresholdUniform {t | thresholdMaskOfReal p t=A}=_
    exact thresholdMaskOfReal_point_mass p hp A (hB.mono (Finset.mem_filter.mp ha).2)
  have hs : μ E=∑ A∈F,ENNReal.ofReal (maskOneSidedGap p A) :=
    hr.trans (Finset.sum_congr rfl hAtom)
  have hMin := (B.image p).min'_mem (hB.image p)
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hMin
  let h := (B.image p).min' (hB.image p)
  have hRange : h∈Icc (0:ℝ) 1 := by
    change (B.image p).min' (hB.image p)∈Icc (0:ℝ) 1
    rw [← he]
    exact hp i
  have hSet : thresholdMaskOfReal p ⁻¹' E = Iio h := by
    ext t
    simp only [mem_preimage,mem_Iio,E,Set.mem_ofPred_eq]
    constructor
    · intro ht
      change t<(B.image p).min' (hB.image p)
      rw [← he]
      exact (Finset.mem_filter.mp (ht hi)).2
    · intro ht j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht.trans_le ((B.image p).min'_le _ (Finset.mem_image_of_mem _ hj))⟩
  rw [← hs,Measure.map_apply (thresholdMaskOfReal_measurable p) hE,hSet,thresholdUniform,
    Measure.restrict_apply isOpen_Iio.measurableSet,
    show Iio h ∩ Ico (0:ℝ) 1=Ico 0 h from by
      ext t
      exact ⟨fun ht=>⟨ht.2.1,ht.1⟩,fun ht=>⟨ht.2,ht.1,ht.2.trans_le hRange.2⟩⟩,Real.volume_Ico,sub_zero]

#print axioms thresholdMaskOfReal_survival
end ThresholdGapMoments

section ActualThresholdIntensities
open scoped Classical
variable {I S : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace S]

def thresholdReferenceDensity (P : I→Measure S) (i : I) (x : S) : ℝ :=
  (min ((P i).rnDeriv (finiteProfileReference P Finset.univ) x) 1).toReal

omit [DecidableEq I] in
theorem thresholdReferenceDensity_bounds (P : I→Measure S) (i : I) (x : S) :
    thresholdReferenceDensity P i x∈Icc (0:ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  unfold thresholdReferenceDensity
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right (a := (P i).rnDeriv _ x) (b := 1))

omit [DecidableEq I] in
theorem thresholdReferenceDensity_measurable (P : I→Measure S) (i : I) :
    Measurable (thresholdReferenceDensity P i) :=
  ((Measure.measurable_rnDeriv _ _).min measurable_const).ennreal_toReal

omit [DecidableEq I] in
theorem thresholdReferenceDensity_rn (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)] (i : I) :
    (fun x=>ENNReal.ofReal (thresholdReferenceDensity P i x))=ᵐ[finiteProfileReference P Finset.univ]
      (P i).rnDeriv (finiteProfileReference P Finset.univ) := by
  let m := finiteProfileReference P Finset.univ
  have hD : P i≤m := finiteProfileReference_dominates P _ (Finset.mem_univ i)
  have h := finite_rnDeriv_mono_of_ac (Measure.absolutelyContinuous_of_le hD)
    (Measure.AbsolutelyContinuous.rfl (μ := m)) hD
  filter_upwards [h,Measure.rnDeriv_self m] with x hx hy
  have hp : (P i).rnDeriv m x≤1 := hx.trans_eq hy
  change ENNReal.ofReal ((min ((P i).rnDeriv m x) 1).toReal)=(P i).rnDeriv m x
  rw [min_eq_left hp,ENNReal.ofReal_toReal (ne_of_lt (hp.trans_lt ENNReal.one_lt_top))]

def maskThresholdDensity (P : I→Measure S) (A : Finset I) (x : S) : ℝ≥0∞ :=
  ENNReal.ofReal (maskOneSidedGap (fun i=>thresholdReferenceDensity P i x) A)

theorem maskThresholdDensity_measurable (P : I→Measure S) (A : Finset I) :
    Measurable (maskThresholdDensity P A) := by
  by_cases hA : A.Nonempty
  · let E := {u : S×ℝ | thresholdMaskOfReal (fun i=>thresholdReferenceDensity P i u.1) u.2=A}
    have hE : MeasurableSet E := by
      have h : E = (⋂ i∈A,{u : S×ℝ | u.2<thresholdReferenceDensity P i u.1}) ∩
          ⋂ j∈Aᶜ,{u : S×ℝ | thresholdReferenceDensity P j u.1≤u.2} := by
        ext u
        simp only [E,Set.mem_ofPred_eq,mem_inter_iff,mem_iInter]
        constructor
        · intro ht
          refine ⟨fun i hi=>?_,fun j hj=>?_⟩
          · have hm : i∈thresholdMaskOfReal (fun i=>thresholdReferenceDensity P i u.1) u.2 := ht.symm ▸ hi
            exact (Finset.mem_filter.mp hm).2
          · apply le_of_not_gt
            intro hlt
            exact (Finset.mem_compl.mp hj) (ht ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩)
        · rintro ⟨hIn,hOut⟩
          ext i
          simp only [thresholdMaskOfReal,Finset.mem_filter,Finset.mem_univ,true_and]
          refine ⟨fun hi=>?_,hIn i⟩
          by_contra hn
          exact (hOut _ (Finset.mem_compl.mpr hn)).not_gt hi
      rw [h]
      exact (MeasurableSet.iInter fun i=>MeasurableSet.iInter fun _=>
          measurableSet_lt measurable_snd ((thresholdReferenceDensity_measurable P i).comp measurable_fst)).inter
        (MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>
          measurableSet_le ((thresholdReferenceDensity_measurable P j).comp measurable_fst) measurable_snd)
    have hm := measurable_measure_prodMk_left (ν := thresholdUniform) hE
    have he : (fun s=>thresholdUniform (Prod.mk s ⁻¹' E))=maskThresholdDensity P A := by
      funext s
      exact thresholdMaskOfReal_point_mass _ (fun i=>thresholdReferenceDensity_bounds P i s) A hA
    rw [← he]
    exact hm
  · have he : maskThresholdDensity P A=(fun _=>0) := by
      funext x
      simp [maskThresholdDensity,maskOneSidedGap,hA]
    rw [he]
    exact measurable_const

theorem maskThresholdDensity_le_one (P : I→Measure S) (A : Finset I) (x : S) :
    maskThresholdDensity P A x≤1 := by
  classical
  by_cases hA : A.Nonempty
  · rw [maskThresholdDensity,← thresholdMaskOfReal_point_mass _
      (fun i=>thresholdReferenceDensity_bounds P i x) A hA]
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  · simp [maskThresholdDensity,maskOneSidedGap,hA]

def maskThresholdPieces (P : I→Measure S) (A : Finset I) : Measure S :=
  (finiteProfileReference P Finset.univ).withDensity (maskThresholdDensity P A)

instance maskThresholdPieces_finite (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)] (A : Finset I) :
    IsFiniteMeasure (maskThresholdPieces P A) :=
  isFiniteMeasure_of_le _ ((withDensity_mono (ae_of_all _ (maskThresholdDensity_le_one P A))).trans_eq
    withDensity_one)

theorem maskThresholdDensity_stateMeet (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)]
    (B : Finset I) (hB : B.Nonempty) :
    ∑ A∈Finset.univ.filter (fun A : Finset I=>B⊆A),maskThresholdPieces P A=stateMeet P B hB := by
  classical
  have hDom (i : I) : P i≪finiteProfileReference P Finset.univ :=
    Measure.absolutelyContinuous_of_le (finiteProfileReference_dominates P _ (Finset.mem_univ i))
  rw [stateMeet_withDensity _ _ _ _ (fun i _=>hDom i)]
  simp only [maskThresholdPieces]
  rw [← withDensity_finite_sum _ _ _ (fun i _=>maskThresholdDensity_measurable P i)]
  apply withDensity_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i=>thresholdReferenceDensity_rn P i)] with x hx
  have h := thresholdMaskOfReal_survival (fun i=>thresholdReferenceDensity P i x)
    (fun i=>thresholdReferenceDensity_bounds P i x) B hB
  simp only [Finset.sum_apply,maskThresholdDensity]
  rw [h]
  unfold finiteDensityMeet
  let p := fun i=>thresholdReferenceDensity P i x
  let F := B.image p
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (F.min'_mem (hB.image p))
  change ENNReal.ofReal (F.min' (hB.image p))=_
  rw [← he,hx i]
  apply le_antisymm
  · apply (Finset.le_inf'_iff hB _).mpr
    intro j hj
    rw [← hx i,← hx j]
    apply ENNReal.ofReal_le_ofReal
    change p i≤p j
    rw [he]
    exact F.min'_le _ (Finset.mem_image_of_mem _ hj)
  · exact Finset.inf'_le _ hi

#print axioms maskThresholdDensity_stateMeet
end ActualThresholdIntensities

section LiteralFiniteThresholdMask
open scoped Classical
variable {I S : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace S]
attribute [local instance] thresholdCubeBorel
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩

def finiteThresholdPoint (A : Finset I) : ThresholdCube I :=
  fun i=>decide (i∈A)

omit [Fintype I] in
theorem finiteThresholdPoint_injective : Injective (finiteThresholdPoint (I:=I)) := by
  intro A B e
  ext i
  exact decide_eq_decide.mp (congrFun e i)

def finiteThresholdDecode (z : ThresholdCube I) : Finset I :=
  Finset.univ.filter fun i=>z i=true

theorem finiteThresholdDecode_point (A : Finset I) :
    finiteThresholdDecode (finiteThresholdPoint A)=A := by ext i; simp [finiteThresholdDecode,finiteThresholdPoint]

theorem finiteThresholdPoint_decode (z : ThresholdCube I) :
    finiteThresholdPoint (finiteThresholdDecode z)=z := by
  funext i
  cases h : z i <;> simp [finiteThresholdPoint,finiteThresholdDecode,h]

omit [Fintype I] in
theorem finiteThresholdPoint_up (i : I) (A : Finset I) :
    finiteThresholdPoint A∈coordUp i ↔ i∈A := by simp [finiteThresholdPoint,coordUp]

omit [Fintype I] in
theorem finiteThresholdPoint_up_all (B A : Finset I) :
    finiteThresholdPoint A∈cubeUpAll B ↔ B⊆A := by
  simp only [cubeUpAll,mem_iInter,finiteThresholdPoint_up]
  rfl

def finiteThresholdAtomic (P : I→Measure S) (i : I) : Measure (ThresholdCube I) :=
  ∑ A∈Finset.univ.filter (fun A : Finset I=>i∈A),
    (maskThresholdPieces P A univ) • Measure.dirac (finiteThresholdPoint A)

instance finiteThresholdAtomic_finite (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)] (i : I) :
    IsFiniteMeasure (finiteThresholdAtomic P i) := ⟨by
  simp only [finiteThresholdAtomic,Measure.finsetSum_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  exact ENNReal.sum_lt_top.mpr fun A _=>measure_lt_top _ _⟩

theorem finiteThresholdAtomic_on_coord (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)] (i : I) :
    (finiteThresholdAtomic P i).restrict (coordUp i)=finiteThresholdAtomic P i := by
  apply Measure.eq_of_le_of_measure_univ_eq Measure.restrict_le_self
  rw [Measure.restrict_apply_univ,finiteThresholdAtomic,Measure.finsetSum_apply,Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun A hA=>?_
  simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [Measure.dirac_apply_of_mem ((finiteThresholdPoint_up i A).mpr (Finset.mem_filter.mp hA).2),mul_one]

theorem finiteThresholdAtomic_positive_moments (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)]
    (i : I) (B : Finset I) (hB : i∈B) :
    finiteThresholdAtomic P i (cubeUpAll B)=stateMeet P B ⟨i,hB⟩ univ := by
  rw [← maskThresholdDensity_stateMeet P B ⟨i,hB⟩,Measure.finsetSum_apply]
  simp only [finiteThresholdAtomic,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]
  rw [Finset.sum_filter,Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _=>?_
  by_cases hn : B⊆A
  · rw [ite_eq_left hn,ite_eq_left (hn hB),
      Measure.dirac_apply_of_mem ((finiteThresholdPoint_up_all B A).mpr hn),mul_one]
  · rw [ite_eq_right hn,Measure.dirac_apply' _ (cubeUpAll_clopen B).1.measurableSet,
      indicator_of_notMem (mt (finiteThresholdPoint_up_all B A).mp hn),mul_zero]
    split <;> rfl

theorem finiteThresholdAtomic_eq (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)] (i : I) :
    finiteThresholdAtomic P i=thresholdExperiment P i := by
  let _ : Nonempty I := ⟨i⟩
  apply thresholdExperiment_canonical
  · exact finiteThresholdAtomic_on_coord P i
  · exact finiteThresholdAtomic_positive_moments P i

theorem thresholdExperiment_atom_formula (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)] (i : I) (A : Finset I) :
    thresholdExperiment P i {finiteThresholdPoint A}=
      if i∈A then maskThresholdPieces P A univ else 0 := by
  rw [← finiteThresholdAtomic_eq P i,finiteThresholdAtomic,Measure.finsetSum_apply,Finset.sum_filter,
    Finset.sum_eq_single A]
  · rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_singleton _),mul_one]
  · intro C _ hC
    rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton _),
      indicator_of_notMem (fun ht=>hC (finiteThresholdPoint_injective (mem_singleton_iff.mp ht))),mul_zero]
    split <;> rfl
  · simp

#print axioms thresholdExperiment_atom_formula
end LiteralFiniteThresholdMask

section PhysicalFiniteThresholdDecoder
open scoped Classical
variable {I S : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace S]
attribute [local instance] thresholdCubeBorel
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩

theorem kernel_comp_finsetSum {X Y J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) (A : Finset J) (p : J→Measure X) :
    K ∘ₘ (∑ j∈A,p j)=∑ j∈A,K ∘ₘ p j := by
  ext1 E hE
  simp only [Measure.bind_apply hE K.aemeasurable,Measure.finsetSum_apply,lintegral_finsetSum_measure]

def finiteThresholdCondition (P : I→Measure S) (A : Finset I) : Measure S :=
  if maskThresholdPieces P A univ=0 then P (Classical.choice ‹Nonempty I›)
  else ((maskThresholdPieces P A univ)⁻¹) • maskThresholdPieces P A

theorem finiteThresholdCondition_probability (P : I→Measure S) [∀ i,IsProbabilityMeasure (P i)]
    (A : Finset I) : IsProbabilityMeasure (finiteThresholdCondition P A) := by
  by_cases h : maskThresholdPieces P A univ=0
  · rw [finiteThresholdCondition,ite_eq_left h]
    infer_instance
  · rw [finiteThresholdCondition,ite_eq_right h]
    exact ⟨by rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩

theorem finiteThresholdCondition_carries (P : I→Measure S) [∀ i,IsProbabilityMeasure (P i)]
    (A : Finset I) : maskThresholdPieces P A univ • finiteThresholdCondition P A=maskThresholdPieces P A := by
  by_cases h : maskThresholdPieces P A univ=0
  · rw [h,zero_smul]
    exact (Measure.measure_univ_eq_zero.mp h).symm
  · rw [finiteThresholdCondition,ite_eq_right h,smul_smul,
      ENNReal.mul_inv_cancel h (measure_ne_top _ _),one_smul]

def finiteThresholdPhysicalKernel (P : I→Measure S) : Kernel (ThresholdCube I) S :=
  ⟨fun z=>finiteThresholdCondition P (finiteThresholdDecode z),measurable_of_countable _⟩

instance finiteThresholdPhysicalKernel_markov (P : I→Measure S) [∀ i,IsProbabilityMeasure (P i)] :
    IsMarkovKernel (finiteThresholdPhysicalKernel P) :=
  ⟨fun z=>finiteThresholdCondition_probability P (finiteThresholdDecode z)⟩

theorem finiteThresholdPhysicalKernel_reports (P : I→Measure S) [∀ i,IsProbabilityMeasure (P i)] (i : I) :
    finiteThresholdPhysicalKernel P ∘ₘ thresholdExperiment P i=P i := by
  rw [← finiteThresholdAtomic_eq P i,finiteThresholdAtomic,kernel_comp_finsetSum]
  simp_rw [Measure.bind_smul _ _ (Kernel.aemeasurable _),
    Measure.dirac_bind (Kernel.measurable _)]
  have hTerm (A : Finset I) :
      maskThresholdPieces P A univ • finiteThresholdPhysicalKernel P (finiteThresholdPoint A)=
        maskThresholdPieces P A := by
    change maskThresholdPieces P A univ • finiteThresholdCondition P (finiteThresholdDecode (finiteThresholdPoint A))=_
    rw [finiteThresholdDecode_point,finiteThresholdCondition_carries]
  simp_rw [hTerm]
  have hS : Finset.univ.filter (fun A : Finset I=>i∈A)=Finset.univ.filter (fun A=>{i}⊆A) := by ext A; simp
  rw [hS,maskThresholdDensity_stateMeet P {i} (Finset.singleton_nonempty _)]
  simp [stateMeet]

#print axioms finiteThresholdPhysicalKernel_reports
end PhysicalFiniteThresholdDecoder

section ActualPushedMaskPieces
open scoped Classical
variable {I X Y : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X] [MeasurableSpace Y]
variable (P : I→Measure X) (Q : I→Measure Y)
variable [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)]
variable (D : PositiveBandArrow Q P)
variable (hD : ∀ i,D.map (Q i)=P i)
variable (hM : ∀ (ρ : Measure Y) [IsFiniteMeasure ρ],
  CountablyGeneratedAC Q ρ→D.map ρ univ=ρ univ)

theorem maskThresholdPieces_le_row (A : Finset I) (i : I) (hi : i∈A) :
    maskThresholdPieces Q A≤Q i := by
  have h := maskThresholdDensity_stateMeet Q {i} (Finset.singleton_nonempty i)
  have he : stateMeet Q {i} (Finset.singleton_nonempty i)=Q i := by simp [stateMeet]
  rw [he] at h
  rw [← h]
  exact Finset.single_le_sum (fun _ _=>bot_le) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Finset.singleton_subset_iff.mpr hi⟩)

omit [∀ i,IsProbabilityMeasure (Q i)] in
theorem maskThresholdPieces_empty : maskThresholdPieces Q ∅=0 := by
  have h : maskThresholdDensity Q (∅ : Finset I)=0 := by
    funext x
    simp [maskThresholdDensity,maskOneSidedGap]
  rw [maskThresholdPieces,h,withDensity_zero]

theorem maskThresholdPieces_band (A : Finset I) :
    CountablyGeneratedAC Q (maskThresholdPieces Q A) := by
  by_cases hn : A.Nonempty
  · obtain ⟨i,hi⟩ := hn
    exact (CountablyGeneratedAC.generator Q i).mono (maskThresholdPieces_le_row Q A i hi)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,maskThresholdPieces_empty]
    exact CountablyGeneratedAC.zero _

def pushedMaskPiece (A : Finset I) : Measure X := D.map (maskThresholdPieces Q A)

include hD in
theorem pushedMaskPiece_le (A : Finset I) :
    pushedMaskPiece P Q D A≤finiteProfileReference P Finset.univ := by
  by_cases hn : A.Nonempty
  · obtain ⟨i,hi⟩ := hn
    calc
      _≤D.map (Q i) := D.map_mono_finite P Q (maskThresholdPieces_le_row Q A i hi)
      _=P i := hD i
      _≤_ := finiteProfileReference_dominates P _ (Finset.mem_univ i)
  · have hzero : maskThresholdPieces Q A=0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hn,maskThresholdPieces_empty]
    calc
      pushedMaskPiece P Q D A=0 := (D.map_congr_finite hzero).trans D.zero
      _≤_ := bot_le

theorem pushedMaskPiece_sum (B : Finset I) (hB : B.Nonempty) :
    ∑ A∈Finset.univ.filter (fun A : Finset I=>B⊆A),pushedMaskPiece P Q D A=
      D.map (stateMeet Q B hB) := by
  exact (D.map_finset_sum_finite P Q _ (maskThresholdPieces Q)).symm.trans
    (D.map_congr_finite (maskThresholdDensity_stateMeet Q B hB))

omit [∀ i,IsProbabilityMeasure (P i)] in
include hM in
theorem pushedMaskPiece_mass (A : Finset I) : pushedMaskPiece P Q D A univ=maskThresholdPieces Q A univ :=
  hM _ (maskThresholdPieces_band Q A)

def clippedUnitDensity (m a : Measure X) (x : X) : ℝ := (min (a.rnDeriv m x) 1).toReal

theorem clippedUnitDensity_bounds (m a : Measure X) (x : X) :
    clippedUnitDensity m a x∈Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right _ _))⟩

theorem clippedUnitDensity_measurable (m a : Measure X) :
    Measurable (clippedUnitDensity m a) :=
  ((Measure.measurable_rnDeriv _ _).min measurable_const).ennreal_toReal

theorem clippedUnitDensity_rep (m a : Measure X) [IsFiniteMeasure m] (h : a≤m) :
    m.withDensity (fun x=>ENNReal.ofReal (clippedUnitDensity m a x))=a := by
  let _ : IsFiniteMeasure a := isFiniteMeasure_of_le _ h
  have ha : a≪m := Measure.absolutelyContinuous_of_le h
  refine (withDensity_congr_ae (μ := m) ?_).trans (Measure.withDensity_rnDeriv_eq a m ha)
  filter_upwards [finite_rnDeriv_mono_of_ac ha (Measure.AbsolutelyContinuous.rfl (μ:=m)) h,
    Measure.rnDeriv_self m] with x hx hy
  have hp : a.rnDeriv m x≤1 := hx.trans_eq hy
  simp [clippedUnitDensity,min_eq_left hp,ENNReal.ofReal_toReal (ne_of_lt (hp.trans_lt ENNReal.one_lt_top))]

def pushedMaskDensity (A : Finset I) (x : X) : ℝ :=
  clippedUnitDensity (finiteProfileReference P Finset.univ) (pushedMaskPiece P Q D A) x

include hD in
theorem pushedMaskDensity_rep (A : Finset I) :
    (finiteProfileReference P Finset.univ).withDensity (fun x=>ENNReal.ofReal (pushedMaskDensity P Q D A x))=
      pushedMaskPiece P Q D A :=
  clippedUnitDensity_rep _ _ (pushedMaskPiece_le P Q D hD A)

include hD in
theorem pushedMaskDensity_sum_row (i : I) :
    (fun x=>maskOneSidedMarginal (fun A=>pushedMaskDensity P Q D A x) i)
      =ᵐ[finiteProfileReference P Finset.univ] thresholdReferenceDensity P i := by
  let m := finiteProfileReference P Finset.univ
  let f (A : Finset I) (x : X) := ENNReal.ofReal (pushedMaskDensity P Q D A x)
  let T := Finset.univ.filter (fun A : Finset I=>i∈A)
  let p (x : X) := ENNReal.ofReal (thresholdReferenceDensity P i x)
  have hf (A : Finset I) : Measurable (f A) :=
    (clippedUnitDensity_measurable m (pushedMaskPiece P Q D A)).ennreal_ofReal
  have hp : Measurable p := (thresholdReferenceDensity_measurable P i).ennreal_ofReal
  have hP : m.withDensity p=P i := by
    rw [withDensity_congr_ae (thresholdReferenceDensity_rn P i),Measure.withDensity_rnDeriv_eq]
    exact Measure.absolutelyContinuous_of_le (finiteProfileReference_dominates P _ (Finset.mem_univ i))
  have hSum : m.withDensity (∑ A∈T,f A)=P i := by
    rw [withDensity_finite_sum _ _ _ (fun A _=>hf A)]
    change ∑ A∈T,m.withDensity (fun x=>ENNReal.ofReal (pushedMaskDensity P Q D A x))=P i
    have hs : (∑ A∈T,m.withDensity (fun x=>ENNReal.ofReal (pushedMaskDensity P Q D A x)))=
      ∑ A∈T,pushedMaskPiece P Q D A := Finset.sum_congr rfl fun A _=>pushedMaskDensity_rep P Q D hD A
    rw [hs]
    have he : T=Finset.univ.filter (fun A : Finset I=>{i}⊆A) := by ext A; simp [T]
    rw [he,pushedMaskPiece_sum]
    exact (D.map_congr_finite (show stateMeet Q {i} (Finset.singleton_nonempty i)=Q i from by simp [stateMeet])).trans (hD i)
  have hST : Measurable (∑ A∈T,f A) := by
    have h' := Finset.measurable_sum T (fun A _=>hf A)
    rw [show (fun x=>∑ A∈T,f A x)=∑ A∈T,f A from (funext fun _=> (Finset.sum_apply ..).symm)] at h'
    exact h'
  have hr := Measure.rnDeriv_withDensity m hST
  rw [hSum,← hP] at hr
  have he := hr.symm.trans (Measure.rnDeriv_withDensity m hp)
  filter_upwards [he] with x hx
  change (∑ A∈T,f A) x=p x at hx
  simp only [Finset.sum_apply] at hx
  have hnon (A : Finset I) : 0≤pushedMaskDensity P Q D A x := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_sum_of_nonneg (fun A _=>hnon A)] at hx
  unfold maskOneSidedMarginal
  rw [← Finset.sum_filter]
  exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun A _=>hnon A)
    (thresholdReferenceDensity_bounds P i x).1).mp hx

#print axioms pushedMaskDensity_sum_row
end ActualPushedMaskPieces

section RealThresholdIntegrals
open scoped Classical
variable {I X Y : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X] [MeasurableSpace Y]
variable (P : I→Measure X) (Q : I→Measure Y)
variable [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)]
variable (D : PositiveBandArrow Q P) (hD : ∀ i,D.map (Q i)=P i)
variable (hM : ∀ (ρ : Measure Y) [IsFiniteMeasure ρ],
  CountablyGeneratedAC Q ρ→D.map ρ univ=ρ univ)

theorem threshold_real_bounded_integrable {S : Type*} [MeasurableSpace S] (m : Measure S) [IsFiniteMeasure m]
    {f : S→ℝ} (hf : Measurable f) (hBound : ∀ s,f s∈Icc (0:ℝ) 1) : Integrable f m := by
  refine (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ fun s=>?_ )
  rw [Real.norm_of_nonneg (hBound s).1]
  exact (hBound s).2

theorem threshold_real_weight_mass {S : Type*} [MeasurableSpace S] (m : Measure S) [IsFiniteMeasure m]
    {f : S→ℝ} (hf : Measurable f) (hBound : ∀ s,f s∈Icc (0:ℝ) 1) :
    ((m.withDensity (fun x=>ENNReal.ofReal (f x))) univ).toReal=∫ x,f x ∂m := by
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x=>(hBound x).1) hf.aestronglyMeasurable]

omit [∀ i,IsProbabilityMeasure (P i)] in
theorem threshold_gap_measurable_and_bounded (A : Finset I) :
    Measurable (fun x=>maskOneSidedGap (fun i=>thresholdReferenceDensity P i x) A) ∧
      ∀ x, maskOneSidedGap (fun i=>thresholdReferenceDensity P i x) A∈Icc (0:ℝ) 1 := by
  have hEq (x : X) :
      maskOneSidedGap (fun i=>thresholdReferenceDensity P i x) A=(maskThresholdDensity P A x).toReal :=
    (ENNReal.toReal_ofReal (maskOneSidedGap_nonneg _ _)).symm
  constructor
  · simpa only [hEq] using (maskThresholdDensity_measurable P A).ennreal_toReal
  · intro x
    rw [hEq]
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    simpa using (ENNReal.toReal_mono ENNReal.one_ne_top (maskThresholdDensity_le_one P A x))

include hD hM in
theorem pushedMaskDensity_real_mass (A : Finset I) :
    ∫ x,pushedMaskDensity P Q D A x ∂finiteProfileReference P Finset.univ=
      (maskThresholdPieces Q A univ).toReal := by
  let m := finiteProfileReference P Finset.univ
  have h := threshold_real_weight_mass m
    (clippedUnitDensity_measurable m (pushedMaskPiece P Q D A))
    (clippedUnitDensity_bounds m (pushedMaskPiece P Q D A))
  change ((m.withDensity (fun x=>ENNReal.ofReal (pushedMaskDensity P Q D A x))) univ).toReal=_ at h
  rw [pushedMaskDensity_rep P Q D hD,pushedMaskPiece_mass P Q D hM] at h
  exact h.symm

theorem thresholdGap_real_mass (A : Finset I) :
    ∫ x,maskOneSidedGap (fun i=>thresholdReferenceDensity P i x) A ∂finiteProfileReference P Finset.univ=
     (maskThresholdPieces P A univ).toReal := by
  rw [← threshold_real_weight_mass _ (threshold_gap_measurable_and_bounded P A).1
    (threshold_gap_measurable_and_bounded P A).2]
  rfl

omit [DecidableEq I] in
theorem thresholdDensity_integral_pairmeet (i j : I) :
    (∫ x,min (thresholdReferenceDensity P i x) (thresholdReferenceDensity P j x)
      ∂finiteProfileReference P Finset.univ)=((P i⊓P j) univ).toReal := by
  let m := finiteProfileReference P Finset.univ
  have hDom (i : I) : P i≪m := Measure.absolutelyContinuous_of_le
    (finiteProfileReference_dominates P _ (Finset.mem_univ i))
  rw [finite_density_meet (hDom i) (hDom j),← threshold_real_weight_mass _ 
    ((thresholdReferenceDensity_measurable P i).min (thresholdReferenceDensity_measurable P j))
    (fun x=>⟨le_min (thresholdReferenceDensity_bounds P i x).1 (thresholdReferenceDensity_bounds P j x).1,
      (min_le_left _ _).trans (thresholdReferenceDensity_bounds P i x).2⟩)]
  congr 2
  apply withDensity_congr_ae
  filter_upwards [thresholdReferenceDensity_rn P i,thresholdReferenceDensity_rn P j] with x hi hj
  rw [ENNReal.ofReal_min,hi,hj]

include hD hM in
theorem pushedMaskDensity_integral_both (i j : I) :
    (∫ x,maskBothMarginal (fun A=>pushedMaskDensity P Q D A x) i j
      ∂finiteProfileReference P Finset.univ)=((Q i⊓Q j) univ).toReal := by
  classical
  let m := finiteProfileReference P Finset.univ
  let _ : Nonempty I := ⟨i⟩
  let B : Finset I := {i,j}
  have hB : B.Nonempty := ⟨i,Finset.mem_insert_self _ _⟩
  let F := Finset.univ.filter (fun A : Finset I=>B⊆A)
  have h (x : X) : maskBothMarginal (fun A=>pushedMaskDensity P Q D A x) i j=
      ∑ A∈F,pushedMaskDensity P Q D A x := by
    simp [maskBothMarginal,F,B,Finset.sum_filter,Finset.insert_subset_iff,Finset.singleton_subset_iff]
  simp_rw [h]
  rw [integral_finsetSum]
  · simp_rw [pushedMaskDensity_real_mass P Q D hD hM]
    have hf (A : Finset I) (_ : A∈F) : maskThresholdPieces Q A univ≠∞ := measure_ne_top _ _
    rw [← ENNReal.toReal_sum hf,← Measure.finsetSum_apply,
      maskThresholdDensity_stateMeet Q B hB, stateMeet_pair]
  · exact fun A _=>threshold_real_bounded_integrable m
      (clippedUnitDensity_measurable _ _) (clippedUnitDensity_bounds _ _)

#print axioms pushedMaskDensity_integral_both
#print axioms thresholdDensity_integral_pairmeet
end RealThresholdIntegrals

section IntegratedThresholdDefect
open scoped Classical
variable {I X Y : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X] [MeasurableSpace Y]
variable (P : I→Measure X) (Q : I→Measure Y)
variable [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)]
variable (D : PositiveBandArrow Q P) (hD : ∀ i,D.map (Q i)=P i)
variable (hM : ∀ (ρ : Measure Y) [IsFiniteMeasure ρ],
  CountablyGeneratedAC Q ρ→D.map ρ univ=ρ univ)

def thresholdPairDefect (i j : I) : ℝ :=
  experimentTV (Q i) (Q j)-experimentTV (P i) (P j)

omit [Fintype I] [DecidableEq I] in
theorem thresholdPairDefect_eq (i j : I) :
    thresholdPairDefect P Q i j=((P i⊓P j) univ).toReal-((Q i⊓Q j) univ).toReal := by
  unfold thresholdPairDefect
  rw [experimentTV_eq_overlapDistance,experimentTV_eq_overlapDistance]
  simp only [overlapDistance,measure_univ,ENNReal.toReal_one]
  ring

def thresholdClippedMass (A : Finset I) : ℝ≥0∞ :=
  ((finiteProfileReference P Finset.univ).withDensity (fun x=>ENNReal.ofReal
    (min (pushedMaskDensity P Q D A x)
      (maskOneSidedGap (fun i=>thresholdReferenceDensity P i x) A)))) univ

omit [∀ i,IsProbabilityMeasure (P i)] in
theorem thresholdClippedMass_le_coarse (A : Finset I) :
    thresholdClippedMass P Q D A≤maskThresholdPieces P A univ :=
  (withDensity_mono (ae_of_all _ fun _=>ENNReal.ofReal_le_ofReal (min_le_right _ _))) _

include hD hM in
theorem thresholdClippedMass_le_fine (A : Finset I) :
    thresholdClippedMass P Q D A≤maskThresholdPieces Q A univ := by
  unfold thresholdClippedMass
  have h : (finiteProfileReference P Finset.univ).withDensity (fun x=>ENNReal.ofReal
      (min (pushedMaskDensity P Q D A x) (maskOneSidedGap (fun i=>thresholdReferenceDensity P i x) A)))≤
      (finiteProfileReference P Finset.univ).withDensity (fun x=>ENNReal.ofReal (pushedMaskDensity P Q D A x)) :=
    withDensity_mono (ae_of_all _ fun x=>ENNReal.ofReal_le_ofReal (min_le_left _ _))
  rw [pushedMaskDensity_rep P Q D hD] at h
  exact (h univ).trans_eq (pushedMaskPiece_mass P Q D hM A)

include hD hM in
theorem thresholdClippedMass_residue (A : Finset I) :
    (maskThresholdPieces Q A univ).toReal-(thresholdClippedMass P Q D A).toReal=
      ∫ x,max 0 (pushedMaskDensity P Q D A x-
        maskOneSidedGap (fun i=>thresholdReferenceDensity P i x) A) ∂finiteProfileReference P Finset.univ := by
  let m := finiteProfileReference P Finset.univ
  let r := pushedMaskDensity P Q D A
  let g := fun x=>maskOneSidedGap (fun i=>thresholdReferenceDensity P i x) A
  have hr (x : X) := clippedUnitDensity_bounds m (pushedMaskPiece P Q D A) x
  have hR : Measurable r := clippedUnitDensity_measurable _ _
  have hg := threshold_gap_measurable_and_bounded P A
  have hcl : Measurable (fun x=>min (r x) (g x)) := hR.min hg.1
  have hC (x : X) : min (r x) (g x)∈Icc (0:ℝ) 1 :=
    ⟨le_min (hr x).1 (hg.2 x).1,(min_le_left _ _).trans (hr x).2⟩
  rw [← pushedMaskDensity_real_mass P Q D hD hM,thresholdClippedMass,
    threshold_real_weight_mass m hcl hC,
    ← integral_sub (threshold_real_bounded_integrable m hR hr) (threshold_real_bounded_integrable m hcl hC)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change r x-min (r x) (g x)=max 0 (r x-g x)
  by_cases h : g x≤r x
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
  · rw [min_eq_left (le_of_not_ge h),sub_self,max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]

theorem thresholdResidue_integrable (A : Finset I) :
    Integrable (fun x=>max 0 (pushedMaskDensity P Q D A x-
      maskOneSidedGap (fun i=>thresholdReferenceDensity P i x) A)) (finiteProfileReference P Finset.univ) := by
  refine threshold_real_bounded_integrable _
    (measurable_const.max ((clippedUnitDensity_measurable _ _).sub
      (threshold_gap_measurable_and_bounded P A).1)) (fun x=>⟨le_max_left _ _,max_le zero_le_one ?_⟩)
  exact (sub_le_self _ (maskOneSidedGap_nonneg _ _)).trans ((clippedUnitDensity_bounds _ _ x).2)

include hD hM in
theorem thresholdPairDefect_integral (i j : I) :
    Integrable (fun x=>maskSymmetricDefect (fun A=>pushedMaskDensity P Q D A x) i j)
      (finiteProfileReference P Finset.univ) ∧
    (∫ x,maskSymmetricDefect (fun A=>pushedMaskDensity P Q D A x) i j ∂finiteProfileReference P Finset.univ)=
      thresholdPairDefect P Q i j := by
  let m := finiteProfileReference P Finset.univ
  let u (x : X) := min (thresholdReferenceDensity P i x) (thresholdReferenceDensity P j x)
  let v (x : X) := maskBothMarginal (fun A=>pushedMaskDensity P Q D A x) i j
  have hu : Integrable u m := threshold_real_bounded_integrable _
    ((thresholdReferenceDensity_measurable P i).min (thresholdReferenceDensity_measurable P j))
    (fun x=>⟨le_min (thresholdReferenceDensity_bounds P i x).1 (thresholdReferenceDensity_bounds P j x).1,
      (min_le_left _ _).trans (thresholdReferenceDensity_bounds P i x).2⟩)
  have hv : Integrable v m := by
    unfold v maskBothMarginal
    refine integrable_finsetSum _ fun A _=>?_ 
    by_cases hj : i∈A ∧ j∈A
    · simp only [ite_eq_left hj]
      exact threshold_real_bounded_integrable m
        (clippedUnitDensity_measurable m (pushedMaskPiece P Q D A))
        (clippedUnitDensity_bounds m (pushedMaskPiece P Q D A))
    · simp only [ite_eq_right hj]
      exact integrable_const 0
  have he : (fun x=>maskSymmetricDefect (fun A=>pushedMaskDensity P Q D A x) i j)=ᵐ[m]
      (fun x=>u x-v x) := by
    filter_upwards [pushedMaskDensity_sum_row P Q D hD i,pushedMaskDensity_sum_row P Q D hD j] with x hi hj
    unfold maskSymmetricDefect
    change maskOneSidedMarginal (fun A=>pushedMaskDensity P Q D A x) i=thresholdReferenceDensity P i x at hi
    change maskOneSidedMarginal (fun A=>pushedMaskDensity P Q D A x) j=thresholdReferenceDensity P j x at hj
    rw [hi,hj]
  exact ⟨(hu.sub hv).congr he.symm,(integral_congr_ae he).trans (by rw [integral_sub hu hv,
    thresholdPairDefect_eq,show ∫ x,u x ∂m=_ from thresholdDensity_integral_pairmeet P i j,
    show ∫ x,v x ∂m=_ from pushedMaskDensity_integral_both P Q D hD hM i j])⟩

include hD hM in
theorem thresholdResidue_total (i : I) :
    (∑ A∈Finset.univ.filter (fun A : Finset I=>i∈A),
      ((maskThresholdPieces Q A univ).toReal-(thresholdClippedMass P Q D A).toReal)) ≤
      ∑ q : I×I,thresholdPairDefect P Q q.1 q.2 := by
  let m := finiteProfileReference P Finset.univ
  let e (A : Finset I) (x : X) := max 0 (pushedMaskDensity P Q D A x-
        maskOneSidedGap (fun i=>thresholdReferenceDensity P i x) A)
  have he (A : Finset I) : Integrable (e A) m := thresholdResidue_integrable P Q D A
  let R (q : I×I) (x : X) := maskSymmetricDefect (fun A=>pushedMaskDensity P Q D A x) q.1 q.2
  simp_rw [thresholdClippedMass_residue P Q D hD hM]
  rw [← integral_finsetSum _ (fun A _=>he A)]
  have heq (q : I×I) : thresholdPairDefect P Q q.1 q.2=∫ x,R q x ∂m :=
    (thresholdPairDefect_integral P Q D hD hM q.1 q.2).2.symm
  simp_rw [heq]
  rw [← integral_finsetSum _ (fun q _=>(thresholdPairDefect_integral P Q D hD hM q.1 q.2).1)]
  apply integral_mono_ae
    (integrable_finsetSum _ fun A _=>he A)
    (integrable_finsetSum _ fun q _=>(thresholdPairDefect_integral P Q D hD hM q.1 q.2).1)
  filter_upwards [ae_all_iff.mpr (pushedMaskDensity_sum_row P Q D hD)] with x hx
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.univ.filter
    (fun A : Finset I=>A.Nonempty)) ?_ ?_).trans ?_
  · exact fun A hA=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,(Finset.mem_filter.mp hA).2⟩⟩
  · exact fun A _ _=>le_max_left _ _
  · have hf : maskOneSidedMarginal (fun A=>pushedMaskDensity P Q D A x)=
      fun j=>thresholdReferenceDensity P j x := funext hx
    have h := mask_positive_excess_total_unordered (fun A=>pushedMaskDensity P Q D A x)
      (fun A=>ENNReal.toReal_nonneg)
    rw [hf] at h
    exact h

#print axioms thresholdResidue_total
end IntegratedThresholdDefect

section PrintedFiniteThresholdStability
open scoped Classical
variable {I X Y : Type*} [Fintype I] [LinearOrder I] [Nonempty I]
variable [MeasurableSpace X] [MeasurableSpace Y]
attribute [local instance] thresholdCubeBorel
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩
variable (P : I→Measure X) (Q : I→Measure Y)
variable [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)]
variable (D : PositiveBandArrow Q P) (hD : ∀ i,D.map (Q i)=P i)
variable (hM : ∀ (ρ : Measure Y) [IsFiniteMeasure ρ],
  CountablyGeneratedAC Q ρ→D.map ρ univ=ρ univ)

local instance thresholdProbabilityP (i : I) : IsProbabilityMeasure (thresholdExperiment P i) :=
  thresholdExperiment_probability P i
local instance thresholdProbabilityQ (i : I) : IsProbabilityMeasure (thresholdExperiment Q i) :=
  thresholdExperiment_probability Q i

omit [Nonempty I] in
theorem finiteThresholdPairDefect_sum_ordered :
    (∑ q : I×I,thresholdPairDefect P Q q.1 q.2)=
      2*(∑ q∈maskInversionPairs I,thresholdPairDefect P Q q.1 q.2) := by
  classical
  let d (q : I×I) := thresholdPairDefect P Q q.1 q.2
  let G := maskInversionPairs I
  let H := Finset.univ.filter fun q : I×I=>q.2<q.1
  have hDis : Disjoint G H := Finset.disjoint_left.mpr fun q hq hr=>
    ((Finset.mem_filter.mp hq).2.not_gt (Finset.mem_filter.mp hr).2)
  have hU (q : I×I) (hq : q∉G∪H) : d q=0 := by
    have he : q.1=q.2 := le_antisymm (le_of_not_gt fun h=>hq
      (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))) (le_of_not_gt fun h=>
      hq (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))))
    unfold d
    rw [he,thresholdPairDefect_eq,inf_idem,inf_idem,measure_univ,measure_univ,sub_self]
  have hImage : G.image Prod.swap=H := by
    ext q
    constructor
    · rintro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
    · intro h
      exact Finset.mem_image.mpr ⟨q.swap,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩,
        Prod.swap_swap _⟩
  have hSum : (∑ q∈G,d q)=∑ q∈H,d q := by
    rw [← hImage,Finset.sum_image Prod.swap_injective.injOn]
    refine Finset.sum_congr rfl fun q _=>?_ 
    unfold d
    rw [thresholdPairDefect_eq,thresholdPairDefect_eq,inf_comm (P q.1) (P q.2),inf_comm (Q q.1) (Q q.2)]
    rfl
  change (∑ q : I×I,d q)=2*(∑ q∈G,d q)
  calc
    _=∑ q∈G∪H,d q := (Finset.sum_subset (Finset.subset_univ _) (fun q _=>hU q)).symm
    _=(∑ q∈G,d q)+(∑ q∈H,d q) := Finset.sum_union hDis
    _=_ := by rw [← hSum,two_mul]

def finiteThresholdCommonPart (i : I) : Measure (ThresholdCube I) :=
  ∑ A∈Finset.univ.filter (fun A : Finset I=>i∈A),
    thresholdClippedMass P Q D A • Measure.dirac (finiteThresholdPoint A)

omit [Nonempty I] in
theorem finiteThresholdCommonPart_le_coarse (i : I) :
    finiteThresholdCommonPart P Q D i≤thresholdExperiment P i := by
  rw [← finiteThresholdAtomic_eq P i]
  refine Finset.sum_le_sum fun A _=>?_ 
  intro E
  simp only [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (thresholdClippedMass_le_coarse P Q D A) bot_le

omit [Nonempty I] in
include hD hM in
theorem finiteThresholdCommonPart_le_fine (i : I) :
    finiteThresholdCommonPart P Q D i≤thresholdExperiment Q i := by
  rw [← finiteThresholdAtomic_eq Q i]
  refine Finset.sum_le_sum fun A _=>?_ 
  intro E
  simp only [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (thresholdClippedMass_le_fine P Q D hD hM A) bot_le

include hD hM in
theorem finiteThresholdCommonPart_residual (i : I) :
    1-((finiteThresholdCommonPart P Q D i) univ).toReal≤
      ∑ q : I×I,thresholdPairDefect P Q q.1 q.2 := by
  have hMass : 1=∑ A∈Finset.univ.filter (fun A : Finset I=>i∈A),(maskThresholdPieces Q A univ).toReal := by
    rw [← ENNReal.toReal_sum (fun A _=>measure_ne_top _ _)]
    have h := congrArg (fun ρ : Measure (ThresholdCube I)=> (ρ univ).toReal) (finiteThresholdAtomic_eq Q i)
    rw [finiteThresholdAtomic,Measure.finsetSum_apply,measure_univ,ENNReal.toReal_one] at h
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] at h
    exact h.symm
  rw [finiteThresholdCommonPart,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [ENNReal.toReal_sum (fun A _=>ne_of_lt ((thresholdClippedMass_le_coarse P Q D A).trans_lt (measure_lt_top _ _))),
    hMass,← Finset.sum_sub_distrib]
  exact thresholdResidue_total P Q D hD hM i

theorem threshold_kernel_mono_measure {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (K : Kernel S T) {a b : Measure S} (h : a≤b) : K ∘ₘ a≤K ∘ₘ b := by
  apply Measure.le_iff.mpr
  intro E hE
  rw [Measure.bind_apply hE K.aemeasurable,Measure.bind_apply hE K.aemeasurable]
  exact lintegral_mono' h le_rfl

include hD hM in
theorem finiteThresholdPhysicalKernel_defect (i : I) :
    experimentTV (finiteThresholdPhysicalKernel Q ∘ₘ thresholdExperiment P i) (Q i)≤
      min 1 (2*(∑ q∈maskInversionPairs I,thresholdPairDefect P Q q.1 q.2)) := by
  let L := finiteThresholdPhysicalKernel Q
  let a := L ∘ₘ thresholdExperiment P i
  let b := L ∘ₘ finiteThresholdCommonPart P Q D i
  have h₁ : b≤a := threshold_kernel_mono_measure L (finiteThresholdCommonPart_le_coarse P Q D i)
  have h₂ : b≤Q i := (threshold_kernel_mono_measure L (finiteThresholdCommonPart_le_fine P Q D hD hM i)).trans_eq
    (finiteThresholdPhysicalKernel_reports Q i)
  have hMeet : b≤a⊓Q i := le_inf h₁ h₂
  have hFinite := ne_top_of_le_ne_top (measure_ne_top a univ) (inf_le_left (a := a) (b := Q i) univ)
  have hReal := ENNReal.toReal_mono hFinite (hMeet univ)
  change experimentTV a (Q i)≤_
  rw [experimentTV_eq_overlapDistance,overlapDistance,measure_univ,ENNReal.toReal_one]
  apply le_min
  · exact sub_le_self _ ENNReal.toReal_nonneg
  · apply (sub_le_sub_left hReal 1).trans
    change 1-((L ∘ₘ finiteThresholdCommonPart P Q D i) univ).toReal≤_
    rw [Measure.comp_apply_univ,← finiteThresholdPairDefect_sum_ordered]
    exact finiteThresholdCommonPart_residual P Q D hD hM i

/-- Theorem 12.3.3: arbitrary measurable observations and a genuine
mass-preserving positive band reduction as input. The one output channel
is a physical Markov kernel on the finite pattern space. -/
theorem printed_threshold_stability (h : ExperimentLE P Q) :
    (∀ i j,0≤thresholdPairDefect P Q i j) ∧
    ∃ L : Kernel (ThresholdCube I) Y, ∃ hL : IsMarkovKernel L,
      letI := hL
      (∀ i,L ∘ₘ thresholdExperiment Q i=Q i) ∧
      ∀ i,experimentTV (L ∘ₘ thresholdExperiment P i) (Q i)≤
        min 1 (2*(∑ q∈maskInversionPairs I,thresholdPairDefect P Q q.1 q.2)) := by
  have hNonneg (i j : I) : 0≤thresholdPairDefect P Q i j := by
    unfold thresholdPairDefect
    rw [experimentTV_eq_overlapDistance,experimentTV_eq_overlapDistance]
    exact sub_nonneg.mpr (experimentLE_pair_distance h i j)
  obtain ⟨K,hK⟩ := h
  let D := signedBandArrow K hK.positive
  refine ⟨hNonneg,finiteThresholdPhysicalKernel Q,finiteThresholdPhysicalKernel_markov Q,
    finiteThresholdPhysicalKernel_reports Q,?_⟩
  exact finiteThresholdPhysicalKernel_defect P Q D (signedMassLeftInverse_arrow_row K hK)
    (signedMassLeftInverse_arrow_mass K hK)

theorem printed_threshold_stability_markov_input (h : MarkovExperimentLE P Q) :
    (∀ i j,0≤thresholdPairDefect P Q i j) ∧
    ∃ L : Kernel (ThresholdCube I) Y, ∃ hL : IsMarkovKernel L,
      letI := hL
      (∀ i,L ∘ₘ thresholdExperiment Q i=Q i) ∧
      ∀ i,experimentTV (L ∘ₘ thresholdExperiment P i) (Q i)≤
        min 1 (2*(∑ q∈maskInversionPairs I,thresholdPairDefect P Q q.1 q.2)) :=
  printed_threshold_stability P Q (markovExperimentLE_implies_band h)

theorem printed_threshold_stability_sup (h : ExperimentLE P Q) :
    (∀ i j,0≤thresholdPairDefect P Q i j) ∧
    ∃ L : Kernel (ThresholdCube I) Y, ∃ hL : IsMarkovKernel L,
      letI := hL
      (∀ i,L ∘ₘ thresholdExperiment Q i=Q i) ∧
      sSup (Set.range (fun i=>experimentTV (L ∘ₘ thresholdExperiment P i) (Q i)))≤
        min 1 (2*(∑ q∈maskInversionPairs I,thresholdPairDefect P Q q.1 q.2)) := by
  obtain ⟨hn,L,hL,hReport,hAll⟩ := printed_threshold_stability P Q h
  let _ := hL
  refine ⟨hn,L,hL,hReport,csSup_le (Set.range_nonempty _) ?_⟩
  rintro _ ⟨i,rfl⟩
  exact hAll i

#print axioms printed_threshold_stability
#print axioms printed_threshold_stability_sup
#print axioms printed_threshold_stability_markov_input
end PrintedFiniteThresholdStability

end
end InvariantsAndUniversality.MeasureGeometry
