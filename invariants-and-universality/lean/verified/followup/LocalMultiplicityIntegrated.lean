module
public import Solution
public import PrintedJointOptimalLaws
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
@[expose] public section
open Set Function MeasureTheory
open scoped ENNReal Cardinal
namespace InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
noncomputable section
universe u

variable {X I : Type*} [MeasurableSpace X]

/-- The actual marked summands that meet a given observable patch in
positive mass. Merely nonempty intersections do not count. -/
def positiveSlots (μ : Measure X) (A : I→Set X) (E : Set X) : Set I :=
  {i | μ (E∩A i)≠0}

def patchCount (μ : Measure X) (A : I→Set X) (E : Set X) : Cardinal :=
  #(positiveSlots μ A E)

theorem positiveSlots_mono (μ : Measure X) (A : I→Set X) :
    Monotone (positiveSlots μ A) := by
  intro D E h i hi e
  exact hi (le_zero_iff.mp ((measure_mono (inter_subset_inter_left _ h)).trans_eq e))

theorem patchCount_mono (μ : Measure X) (A : I→Set X) :
    Monotone (patchCount μ A) := by
  intro D E h
  exact Cardinal.mk_le_mk_of_subset (positiveSlots_mono μ A h)

/-- Here a null patch satisfies stability vacuously. -/
def StableCount (μ : Measure X) (A : I→Set X) (E : Set X) : Prop :=
  ∀ D⊆E,MeasurableSet D→μ D≠0→patchCount μ A D=patchCount μ A E

theorem StableCount.restrict {μ : Measure X} {A : I→Set X} {E D : Set X}
    (h : StableCount μ A E) (hDE : D⊆E) (mD : MeasurableSet D) :
    StableCount μ A D := by
  intro C hCD mC hc
  have hd : μ D≠0 := fun e=>hc (measure_mono_null hCD e)
  exact (h C (hCD.trans hDE) mC hc).trans (h D hDE mD hd).symm

theorem exists_positive_patch_stable_count (μ : Measure X) (A : I→Set X)
    (E : Set X) (mE : MeasurableSet E) (eE : μ E≠0) :
    ∃ D⊆E, MeasurableSet D ∧ μ D≠0 ∧ StableCount μ A D := by
  let C : Set Cardinal := {k | ∃ D⊆E,MeasurableSet D ∧ μ D≠0 ∧ k=patchCount μ A D}
  have ne : C.Nonempty := ⟨patchCount μ A E,E,subset_rfl,mE,eE,rfl⟩
  obtain ⟨c,⟨D,hDE,mD,eD,rfl⟩,hmin⟩ := WellFounded.has_min wellFounded_lt C ne
  refine ⟨D,hDE,mD,eD,?_⟩
  intro F hFD mF eF
  have hFc : patchCount μ A F∈C := ⟨F,hFD.trans hDE,mF,eF,rfl⟩
  exact le_antisymm (patchCount_mono μ A hFD) (le_of_not_gt (hmin _ hFc))

theorem empty_stable_count (μ : Measure X) (A : I→Set X) :
    StableCount μ A ∅ := by
  intro D hD _ h
  exact False.elim (h (measure_mono_null hD measure_empty))

/-- Literal countable measurable partition after throwing away a null
remainder; each constituent cardinal is constant on all positive subpatches. -/
theorem stable_count_partition (μ : Measure X) [IsFiniteMeasure μ] (A : I→Set X)
    (E : Set X) (mE : MeasurableSet E) :
    ∃ F : ℕ→Set X,(∀ n,MeasurableSet (F n)) ∧ (∀ n,F n⊆E) ∧
      Pairwise (Disjoint on F) ∧ μ (E\⋃ n,F n)=0 ∧ ∀ n,StableCount μ A (F n) := by
  classical
  let P := {D : Set X // D⊆E ∧ MeasurableSet D ∧ StableCount μ A D}
  let e : P := ⟨∅,empty_subset _,MeasurableSet.empty,empty_stable_count μ A⟩
  obtain ⟨J,hJ,hcov⟩ := finiteMeasure_countable_essential_cover μ (fun D : P=>D.1)
    (fun D=>D.2.2.1)
  let J' := insert e J
  have ct : J'.Countable := hJ.insert _
  let u (n : ℕ) : P := Set.enumerateCountable ct e n
  have mr (n : ℕ) : MeasurableSet (u n).1 := (u n).2.2.1
  let U := ⋃ n,(u n).1
  have mU : MeasurableSet U := MeasurableSet.iUnion mr
  have hU (D : P) : μ (D.1\U)=0 := by
    apply measure_mono_null _ (hcov D)
    refine sdiff_subset_sdiff_right ?_
    intro x hx
    obtain ⟨j,hxj⟩ := mem_iUnion.mp hx
    have h : j.1∈range u := by
      have ee : range u=J' := Set.range_enumerateCountable_of_mem ct (mem_insert _ _)
      exact ee.symm ▸ mem_insert_of_mem _ j.2
    obtain ⟨n,hn⟩ := h
    exact mem_iUnion.mpr ⟨n,hn.symm ▸ hxj⟩
  have conull : μ (E\U)=0 := by
    by_contra hn
    obtain ⟨D,hD,mD,eD,sD⟩ := exists_positive_patch_stable_count μ A (E\U) (mE.diff mU) hn
    have ee : D\U=D := sdiff_eq_left.mpr (disjoint_right.2 fun _ hu hd=>(hD hd).2 hu)
    exact eD (ee ▸ hU ⟨D,hD.trans sdiff_subset,mD,sD⟩)
  let F := disjointed (fun n=>(u n).1)
  have mm (n : ℕ) : MeasurableSet (F n) := MeasurableSet.disjointed mr _
  have sf (n : ℕ) : F n⊆(u n).1 := disjointed_subset _ _
  refine ⟨F,mm,fun n=>(sf n).trans (u n).2.1,disjoint_disjointed _,?_,?_⟩
  · rw [show (⋃ n,F n)=U from iUnion_disjointed]
    exact conull
  · exact fun n=>(u n).2.2.2.restrict (sf n) (mm n)


/-- One full-capacity track in a bank; all selected pieces are actual
measurable base sets and at most countably many slots are used. -/
structure SlotRow (μ : Measure X) (A : I→Set X) (E : Set X) where
  cell : I→Set X
  meas : ∀ i,MeasurableSet (cell i)
  inside : ∀ i,cell i⊆E∩A i
  separate : Pairwise (Disjoint on cell)
  support_countable : {i | (cell i).Nonempty}.Countable
  full : μ (E\⋃ i,cell i)=0

def SlotRow.used {μ : Measure X} {A : I→Set X} {E : Set X} (r : SlotRow μ A E) :
    Set I :=
  {i | (r.cell i).Nonempty}

theorem SlotRow.measurable_union {μ : Measure X} {A : I→Set X} {E : Set X}
    (r : SlotRow μ A E) : MeasurableSet (⋃ i,r.cell i) := by
  classical
  have h : (⋃ i,r.cell i)=⋃ i : r.used,r.cell i := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨i,⟨x,hi⟩⟩,hi⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i.1,hi⟩
  rw [h]
  let _ : Countable r.used := r.support_countable.to_subtype
  exact MeasurableSet.iUnion fun i=>r.meas i

theorem slotRow_exists (μ : Measure X) [IsFiniteMeasure μ]
    (A : I→Set X) (mA : ∀ i,MeasurableSet (A i)) {E : Set X} (mE : MeasurableSet E)
    (cov : ∀ D⊆E,MeasurableSet D→μ D≠0→∃ i,μ (D∩A i)≠0) :
    Nonempty (SlotRow μ A E) := by
  classical
  let R (i : I) := E∩A i
  obtain ⟨J,hJ,hC⟩ := finiteMeasure_countable_essential_cover μ R (fun i=>mE.inter (mA i))
  let J' : Set (Option I) := insert none (some '' J)
  have cj : J'.Countable := (hJ.image some).insert none
  let u := Set.enumerateCountable cj none
  let B (i : Option I) : Set X := i.elim ∅ R
  let S (n : ℕ) := B (u n)
  have mS (n : ℕ) : MeasurableSet (S n) := by
    dsimp [S,B]
    cases u n with
    | none => exact MeasurableSet.empty
    | some i => exact mE.inter (mA i)
  let D := disjointed S
  have mD (n : ℕ) : MeasurableSet (D n) := MeasurableSet.disjointed mS n
  have sD (n : ℕ) : D n⊆S n := disjointed_subset _ _
  have aD : Pairwise (Disjoint on D) := disjoint_disjointed _
  let C (i : I) := ⋃ n : {n // u n=some i}, D n.1
  have ci (i : I) : C i⊆R i := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    have h := sD n.1 hn
    change x∈B (u n) at h
    rw [n.2] at h
    exact h
  have cc : {i | (C i).Nonempty}.Countable := by
    apply ((Set.countable_range u).preimage (Option.some_injective I)).mono
    intro i hi
    obtain ⟨x,hx⟩ := hi
    obtain ⟨n,_⟩ := mem_iUnion.mp hx
    exact ⟨n.1,n.2⟩
  have cu : (⋃ i,C i)=⋃ n,D n := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hx⟩ := mem_iUnion.mp hx
      obtain ⟨n,hx⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨n.1,hx⟩
    · intro hx
      obtain ⟨n,hx⟩ := mem_iUnion.mp hx
      cases e : u n with
      | none =>
        have he := sD n hx
        change x∈B (u n) at he
        rw [e] at he
        exact False.elim he
      | some i => exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨n,e⟩,hx⟩⟩
  have cdis : Pairwise (Disjoint on C) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨n,hni⟩ := mem_iUnion.mp hi
    obtain ⟨m,hmj⟩ := mem_iUnion.mp hj
    have ne : n.1≠m.1 := fun h=>hij (Option.some.inj (n.2.symm.trans (h ▸ m.2)))
    exact disjoint_left.mp (aD ne) hni hmj
  have claim : (⋃ j : J,R j)⊆⋃ n,S n := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    have h : some j.1∈range u := by
      rw [Set.range_enumerateCountable_of_mem cj (mem_insert _ _)]
      exact mem_insert_of_mem _ ⟨j.1,j.2,rfl⟩
    obtain ⟨n,hn⟩ := h
    exact mem_iUnion.mpr ⟨n,by change x∈B (u n); rw [hn]; exact hj⟩
  refine ⟨⟨C,fun i=>MeasurableSet.iUnion fun n=>mD n.1,ci,cdis,cc,?_⟩⟩
  rw [cu,iUnion_disjointed]
  by_contra hn
  obtain ⟨i,hi⟩ := cov (E\⋃ n,S n) sdiff_subset (mE.diff (MeasurableSet.iUnion mS)) hn
  apply hi
  apply measure_mono_null _ (hC i)
  intro x hx
  exact ⟨⟨hx.1.1,hx.2⟩,fun hy=>hx.1.2 (claim hy)⟩

#print axioms slotRow_exists

theorem SlotRow.exists_positive_cell {μ : Measure X} {A : I→Set X} {E : Set X}
    (r : SlotRow μ A E) {F : Set X} (hF : F⊆E) (eF : μ F≠0) :
    ∃ i,μ (F∩r.cell i)≠0 := by
  classical
  by_contra! hn
  let _ : Countable r.used := r.support_countable.to_subtype
  let V := ⋃ i : r.used,r.cell i
  have hV : (⋃ i,r.cell i)=V := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨i,x,hi⟩,hi⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i.1,hi⟩
  have nv : μ (F∩V)=0 := by
    rw [show F∩V=⋃ i : r.used,F∩r.cell i from inter_iUnion _ _]
    exact measure_iUnion_null fun i=>hn i.1
  have nr : μ (F\V)=0 := measure_mono_null (sdiff_subset_sdiff_left hF) (by rw [← hV]; exact r.full)
  have eq : F=(F∩V)∪(F\V) := by ext x; simp
  exact eF (eq.symm ▸ measure_union_null nv nr)

theorem finite_slot_histories_constant (μ : Measure X) (A : I→Set X) {E : Set X}
    (L : List (SlotRow μ A E)) {F : Set X} (hF : F⊆E) (mF : MeasurableSet F) (eF : μ F≠0) :
    ∃ (P : Set X) (J : Finset I),P⊆F ∧ MeasurableSet P ∧ μ P≠0 ∧ J.card≤L.length ∧
      ∀ r∈L,∃ i∈J,P⊆r.cell i := by
  classical
  induction L generalizing F with
  | nil =>
    exact ⟨F,∅,subset_rfl,mF,eF,by simp,by simp⟩
  | cons r L ih =>
    obtain ⟨i,hi⟩ := r.exists_positive_cell hF eF
    let G := F∩r.cell i
    obtain ⟨P,J,hPG,mP,eP,hJ,hL⟩ := ih (F:=G) (inter_subset_left.trans hF)
      (mF.inter (r.meas i)) hi
    refine ⟨P,insert i J,hPG.trans inter_subset_left,mP,eP,?_,?_⟩
    · simpa only [List.length_cons] using (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hJ)
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨i,Finset.mem_insert_self _ _,hPG.trans inter_subset_right⟩
      · obtain ⟨j,hj,hP⟩ := hL s hs
        exact ⟨j,Finset.mem_insert_of_mem hj,hP⟩

def RowsDisjoint {μ : Measure X} {A : I→Set X} {E : Set X}
    (r s : SlotRow μ A E) : Prop :=
  ∀ i,Disjoint (r.cell i) (s.cell i)

theorem RowsDisjoint.symm {μ : Measure X} {A : I→Set X} {E : Set X} {r s : SlotRow μ A E}
    (h : RowsDisjoint r s) : RowsDisjoint s r := fun i=>(h i).symm

theorem extend_finite_slot_history (μ : Measure X) [IsFiniteMeasure μ]
    (A : I→Set X) (mA : ∀ i,MeasurableSet (A i)) {E : Set X} (mE : MeasurableSet E)
    (stable : StableCount μ A E) (L : List (SlotRow μ A E)) (lim : (L.length : Cardinal)<patchCount μ A E) :
    ∃ r : SlotRow μ A E,∀ s∈L,RowsDisjoint r s := by
  classical
  let R (i : I) := A i \ ⋃ rr : {r // r∈L},rr.1.cell i
  have mR (i : I) : MeasurableSet (R i) := by
    have e : ({r | r∈L} : Set (SlotRow μ A E))=(L.toFinset : Set (SlotRow μ A E)) := by ext r; simp
    have h : ({r | r∈L} : Set (SlotRow μ A E)).Countable := e.symm ▸ L.toFinset.countable_toSet
    let _ : Countable {r // r∈L} := h.to_subtype
    exact (mA i).diff (MeasurableSet.iUnion fun r=>r.1.meas i)
  have cov {D : Set X} (hDE : D⊆E) (mD : MeasurableSet D) (eD : μ D≠0) :
      ∃ i,μ (D∩R i)≠0 := by
    obtain ⟨P,J,hPD,mP,eP,hJ,hfixed⟩ := finite_slot_histories_constant μ A L hDE mD eD
    have pes : patchCount μ A P=patchCount μ A E := stable P (hPD.trans hDE) mP eP
    have ex : ∃ i∈positiveSlots μ A P,i∉J := by
      by_contra! ne
      have h : positiveSlots μ A P⊆(J : Set I) := ne
      have hb : patchCount μ A P≤(J.card : Cardinal) :=
        (Cardinal.mk_le_mk_of_subset h).trans_eq Cardinal.mk_coe_finset
      exact lim.not_ge (pes ▸ hb.trans (by exact_mod_cast hJ))
    obtain ⟨i,hi,hnot⟩ := ex
    refine ⟨i,fun hn=>hi (measure_mono_null ?_ hn)⟩
    intro x hx
    refine ⟨hPD hx.1,hx.2,?_⟩
    intro hh
    obtain ⟨rr,hr⟩ := mem_iUnion.mp hh
    obtain ⟨j,hj,hPx⟩ := hfixed rr.1 rr.2
    exact disjoint_left.mp (rr.1.separate (fun hj' : j=i=>hnot (hj' ▸ hj))) (hPx hx.1) hr
  obtain ⟨r⟩ := slotRow_exists μ R mR mE (fun _=>cov)
  let s : SlotRow μ A E :=
    ⟨r.cell,r.meas,fun i x hx=>⟨(r.inside i hx).1,(r.inside i hx).2.1⟩,r.separate,
      r.support_countable,r.full⟩
  refine ⟨s,?_⟩
  intro s' hs i
  exact disjoint_left.mpr fun x hx hy=>(r.inside i hx).2.2 (mem_iUnion.mpr ⟨⟨s',hs⟩,hy⟩)

#print axioms finite_slot_histories_constant
#print axioms extend_finite_slot_history

theorem extend_small_slot_history {K : Type u} (μ : Measure X) [IsFiniteMeasure μ]
    {I : Type u} (A : I→Set X) (mA : ∀ i,MeasurableSet (A i)) {E : Set X} (mE : MeasurableSet E)
    (stable : StableCount μ A E) (unc : ℵ₀<patchCount μ A E)
    (old : K→SlotRow μ A E) (lim : #K<patchCount μ A E) :
    ∃ r : SlotRow μ A E,∀ k,RowsDisjoint r (old k) := by
  classical
  let U := ⋃ k,(old k).used
  have hU : #U<patchCount μ A E := by
    rcases isEmpty_or_nonempty K with h | h
    · have e : U=∅ := Set.iUnion_of_empty _
      have hz : #U=0 := Cardinal.mk_eq_zero_iff.mpr ⟨fun ⟨i,hi⟩=>by
        have hh : i∈(∅ : Set I) := e ▸ hi
        exact hh⟩
      rw [hz]
      exact Cardinal.aleph0_pos.trans unc
    · exact ((Cardinal.mk_iUnion_le (fun k=>(old k).used)).trans (mul_le_mul' le_rfl
      (ciSup_le (fun k=>Cardinal.le_aleph0_iff_set_countable.mpr (old k).support_countable)))).trans_lt
        (Cardinal.mul_lt_of_lt unc.le lim unc)
  let R (i : I) := if i∈U then ∅ else A i
  have mR (i : I) : MeasurableSet (R i) := by by_cases hi : i∈U <;> simp [R,hi,mA i]
  have cov (D : Set X) (hDE : D⊆E) (mD : MeasurableSet D) (eD : μ D≠0) :
      ∃ i,μ (D∩R i)≠0 := by
    have es : ∃ i∈positiveSlots μ A D,i∉U := by
      by_contra! ne
      exact hU.not_ge (stable D hDE mD eD ▸ Cardinal.mk_le_mk_of_subset ne)
    obtain ⟨i,hi,ni⟩ := es
    exact ⟨i,by simpa only [R,ite_eq_right ni,positiveSlots,mem_ofPred_eq] using hi⟩
  obtain ⟨r⟩ := slotRow_exists μ R mR mE cov
  have le (i : I) : R i⊆A i := by by_cases h : i∈U <;> simp [R,h]
  let s : SlotRow μ A E :=
    ⟨r.cell,r.meas,fun i=>(r.inside i).trans (inter_subset_inter_right _ (le i)),
      r.separate,r.support_countable,r.full⟩
  refine ⟨s,fun k i=>disjoint_left.mpr fun x hx ho=>?_⟩
  have h : i∈U := mem_iUnion.mpr ⟨k,x,ho⟩
  have en := (r.inside i hx).2
  simp only [R,ite_eq_left h,mem_empty_iff_false] at en

/-- Exact cardinal number of compatible tracks can be realized from every
stable patch. The construction distinguishes finite histories from
genuinely uncountable initial segments, including singular limit sizes. -/
theorem stable_count_tracks {I : Type u} (μ : Measure X) [IsFiniteMeasure μ]
    (A : I→Set X) (mA : ∀ i,MeasurableSet (A i)) {E : Set X} (mE : MeasurableSet E)
    (stable : StableCount μ A E) :
    ∃ T : Type u,#T=patchCount μ A E ∧
      ∃ r : T→SlotRow μ A E,Pairwise (RowsDisjoint on r) := by
  classical
  let Λ := patchCount μ A E
  let T := (Cardinal.ord Λ).ToType
  have nT : #T=Λ := (Cardinal.mk_toType _).trans (Cardinal.card_ord _)
  refine ⟨T,nT,?_⟩
  let step (t : T) (p : ∀ s : T,s<t→SlotRow μ A E) :
      {r : SlotRow μ A E // ∀ s : T,∀ hs : s<t,RowsDisjoint r (p s hs)} := by
    let K := {s : T // s<t}
    have bK : #K<Λ := by
      change #(Iio t)<Λ
      exact (Cardinal.mk_Iio_lt t ((congrArg Cardinal.ord nT).trans
        (Ordinal.type_toType _).symm)).trans_le nT.le
    by_cases big : ℵ₀<Λ
    · let old (s : K) := p s.1 s.2
      have h := extend_small_slot_history μ A mA mE stable big old bK
      exact ⟨Classical.choose h,fun s hs=>Classical.choose_spec h ⟨s,hs⟩⟩
    · have bfin : Finite K := Cardinal.mk_lt_aleph0_iff.1 (bK.trans_le (le_of_not_gt big))
      let _ : Finite K := bfin
      let _ : Fintype K := Fintype.ofFinite K
      let L := (Finset.univ : Finset K).toList.map (fun s=>p s.1 s.2)
      have sz : (L.length:Cardinal)=#K := by
        simp only [L,List.length_map,Finset.length_toList,Finset.card_univ,Cardinal.mk_fintype]
      have h := extend_finite_slot_history μ A mA mE stable L (sz ▸ bK)
      exact ⟨Classical.choose h,fun s hs=>Classical.choose_spec h _ <|
        List.mem_map.mpr ⟨⟨s,hs⟩,by simp,rfl⟩⟩
  let r : T→SlotRow μ A E := wellFounded_lt.fix fun t old=>(step t old).1
  have e (t : T) : r t=(step t (fun s _=>r s)).1 := wellFounded_lt.fix_eq _ _
  refine ⟨r,?_⟩
  intro s t hst
  change RowsDisjoint (r s) (r t)
  rcases lt_or_gt_of_ne hst with h | h
  · rw [e t]
    exact ((step t (fun s _=>r s)).2 s h).symm
  · rw [e s]
    exact (step s (fun s _=>r s)).2 t h

#print axioms extend_small_slot_history
#print axioms stable_count_tracks

theorem SlotRow.positive_slots_full {μ : Measure X} {A : I→Set X} {E : Set X}
    (r : SlotRow μ A E) :
    μ (E\⋃ i : positiveSlots μ A E,r.cell i)=0 := by
  classical
  let V := ⋃ i : {i // i∈r.used ∧ i∉positiveSlots μ A E},r.cell i.1
  let W := ⋃ i : positiveSlots μ A E,r.cell i.1
  have ct : Countable {i // i∈r.used ∧ i∉positiveSlots μ A E} :=
    (r.support_countable.mono (fun _ hi=>hi.1)).to_subtype
  let _ := ct
  have nv : μ V=0 := measure_iUnion_null fun i=>
    measure_mono_null (r.inside i.1) (not_ne_iff.mp i.2.2)
  have e : (⋃ i,r.cell i)=V∪W := by
    ext x
    simp only [mem_iUnion,mem_union,V,W]
    constructor
    · rintro ⟨i,hi⟩
      by_cases h : i∈positiveSlots μ A E
      · exact Or.inr ⟨⟨i,h⟩,hi⟩
      · exact Or.inl ⟨⟨i,⟨x,hi⟩,h⟩,hi⟩
    · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
      · exact ⟨i.1,hi⟩
      · exact ⟨i.1,hi⟩
  have r0 : μ (E\ (V∪W))=0 := e ▸ r.full
  refine measure_mono_null ?_ (measure_union_null r0 nv)
  intro x hx
  by_cases h : x∈V
  · exact mem_union_right _ h
  · exact mem_union_left _ ⟨hx.1,fun hu=>hu.elim h hx.2⟩

/-- Cardinal upper bound for physical full tracks. The finite case uses
one real point after intersecting a finite test family, not an intersection
of all null-set exclusions over an uncountable index. -/
theorem slotTracks_cardinal_bound {I T : Type u} (μ : Measure X) [IsFiniteMeasure μ]
    (A : I→Set X) {E : Set X} (eE : μ E≠0)
    (r : T→SlotRow μ A E) (sep : Pairwise (RowsDisjoint on r)) :
    #T≤patchCount μ A E := by
  classical
  let J := positiveSlots μ A E
  change #T≤#J
  rcases le_or_gt ℵ₀ (#J) with hj | hj
  · have ex (t : T) : ∃ i : J,μ ((r t).cell i.1)≠0 := by
      obtain ⟨i,hi⟩ := (r t).exists_positive_cell (F:=E) subset_rfl eE
      have hn : μ ((r t).cell i)≠0 := fun hn=>hi (measure_mono_null inter_subset_right hn)
      exact ⟨⟨i,fun h=>hn (measure_mono_null ((r t).inside i) h)⟩,hn⟩
    choose f hf using ex
    let _ : Nonempty J := Cardinal.mk_ne_zero_iff.mp ((Cardinal.aleph0_pos.trans_le hj).ne')
    let B (i : J) := {t : T | f t=i}
    have ct (i : J) : (B i).Countable := by
      have c := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top₀ μ
        (As:=fun t=>(r t).cell i.1) (fun t=>((r t).meas _).nullMeasurableSet)
        (fun _ _ h=>(sep h i.1).aedisjoint) (measure_ne_top _ _)
      apply c.mono
      intro t ht
      change f t=i at ht
      exact pos_iff_ne_zero.mpr (ht ▸ hf t)
    have e : (⋃ i,B i)=univ := by
      ext t
      simp only [mem_iUnion,mem_univ,iff_true]
      exact ⟨f t,rfl⟩
    calc
      #T=#(⋃ i,B i) := by simp [e]
      _≤#J * ⨆ i,#(B i) := Cardinal.mk_iUnion_le B
      _≤#J*ℵ₀ := mul_le_mul' le_rfl (ciSup_le fun i=>Cardinal.le_aleph0_iff_set_countable.mpr (ct i))
      _=#J := Cardinal.mul_aleph0_eq hj
  · let _ : Finite J := Cardinal.mk_lt_aleph0_iff.1 hj
    let _ : Fintype J := Fintype.ofFinite J
    rw [Cardinal.mk_fintype (α:=J)]
    have hb := @Cardinal.mk_le_iff_forall_finset_subset_card_le T (Fintype.card J) (Set.univ : Set T)
    rw [← Cardinal.mk_univ (α:=T)]
    apply hb.2
    intro S _hS
    let N (t : S) := E \ ⋃ i : J,(r t.1).cell i.1
    have null : μ (⋃ t : S,N t)=0 := measure_iUnion_null fun t=>(r t.1).positive_slots_full
    have e : μ (E\⋃ t : S,N t)=μ E := measure_sdiff_null' (measure_mono_null inter_subset_right null)
    have ep : (E\⋃ t : S,N t).Nonempty :=
      nonempty_of_measure_ne_zero (e ▸ eE)
    obtain ⟨x,hx⟩ := ep
    have ex (t : S) : ∃ j : J,x∈(r t.1).cell j.1 := by
      have h : x∉N t := fun hh=>hx.2 (mem_iUnion.mpr ⟨t,hh⟩)
      exact mem_iUnion.mp (by_contra fun ny=>h ⟨hx.1,ny⟩)
    choose f hf using ex
    have inj : Injective f := by
      intro t s h
      by_contra ne
      have td : t.1≠s.1 := fun e=>ne (Subtype.ext e)
      have disj := sep td (f s).1
      exact disjoint_left.mp disj (h ▸ hf t) (hf s)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

#print axioms SlotRow.positive_slots_full
#print axioms slotTracks_cardinal_bound

def SlotRow.restrict {μ : Measure X} {A : I→Set X} {E : Set X}
    (r : SlotRow μ A E) {D : Set X} (hDE : D⊆E) (mD : MeasurableSet D) :
    SlotRow μ A D where
  cell i := D∩r.cell i
  meas i := mD.inter (r.meas i)
  inside i := fun _ h=>⟨h.1,(r.inside i h.2).2⟩
  separate i j h := (r.separate h).mono inter_subset_right inter_subset_right
  support_countable := r.support_countable.mono (fun _ h=>h.mono inter_subset_right)
  full := by
    apply measure_mono_null _ r.full
    intro x h
    refine ⟨hDE h.1,?_⟩
    intro hh
    obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    exact h.2 (mem_iUnion.mpr ⟨i,h.1,hi⟩)

theorem SlotRow.restrict_disjoint {μ : Measure X} {A : I→Set X} {E : Set X}
    {r s : SlotRow μ A E} (h : RowsDisjoint r s) {D : Set X} (hDE : D⊆E)
    (mD : MeasurableSet D) : RowsDisjoint (r.restrict hDE mD) (s.restrict hDE mD) :=
  fun i=>(h i).mono inter_subset_right inter_subset_right

def SlotRow.nullRow (μ : Measure X) (A : I→Set X) (E : Set X) (ne : μ E=0) :
    SlotRow μ A E where
  cell _ := ∅
  meas _ := MeasurableSet.empty
  inside _ := empty_subset _
  separate := fun _ _ _=>by simp
  support_countable := by simp
  full := measure_mono_null sdiff_subset ne

theorem SlotRow.nullRow_disjoint (μ : Measure X) (A : I→Set X) (E : Set X) (ne : μ E=0) :
    RowsDisjoint (SlotRow.nullRow μ A E ne) (SlotRow.nullRow μ A E ne) :=
  fun _=>by simp [SlotRow.nullRow]

/-- Stitch tracks over a literal disjoint countable base partition.
All null residuals are discarded inside the original sigma-field. -/
def SlotRow.paste (μ : Measure X) (A : I→Set X) {E : Set X}
    (D : ℕ→Set X) (hDE : ∀ n,D n⊆E) (cov : μ (E\⋃ n,D n)=0)
    (r : ∀ n,SlotRow μ A (D n)) (dj : Pairwise (Disjoint on D)) : SlotRow μ A E where
  cell i := ⋃ n,(r n).cell i
  meas i := MeasurableSet.iUnion fun n=>(r n).meas i
  inside i := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    have h := (r n).inside i hn
    exact ⟨hDE n h.1,h.2⟩
  separate := by
    intro i j hij
    refine disjoint_left.mpr fun x hxi hxj=>?_
    obtain ⟨n,hn⟩ := mem_iUnion.mp hxi
    obtain ⟨m,hm⟩ := mem_iUnion.mp hxj
    by_cases e : n=m
    · subst m
      exact disjoint_left.mp ((r n).separate hij) hn hm
    · exact disjoint_left.mp (dj e) ((r n).inside i hn).1 ((r m).inside j hm).1
  support_countable := by
    refine (countable_iUnion (fun n=>(r n).support_countable)).mono ?_
    intro i hi
    obtain ⟨x,hx⟩ := hi
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n,x,hn⟩
  full := by
    refine measure_mono_null ?_ (measure_union_null cov
      (measure_iUnion_null fun n=>(r n).full))
    intro x hx
    by_cases h : x∈⋃ n,D n
    · obtain ⟨n,hn⟩ := mem_iUnion.mp h
      refine mem_union_right _ (mem_iUnion.mpr ⟨n,hn,?_⟩)
      intro hh
      obtain ⟨i,hi⟩ := mem_iUnion.mp hh
      exact hx.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨n,hi⟩⟩)
    · exact mem_union_left _ ⟨hx.1,h⟩

theorem SlotRow.paste_disjoint (μ : Measure X) (A : I→Set X) {E : Set X}
    (D : ℕ→Set X) (hDE : ∀ n,D n⊆E) (cov : μ (E\⋃ n,D n)=0)
    (r s : ∀ n,SlotRow μ A (D n)) (dj : Pairwise (Disjoint on D))
    (h : ∀ n,RowsDisjoint (r n) (s n)) :
    RowsDisjoint (SlotRow.paste μ A D hDE cov r dj) (SlotRow.paste μ A D hDE cov s dj) := by
  intro i
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  obtain ⟨m,hm⟩ := mem_iUnion.mp hy
  by_cases e : n=m
  · subst m
    exact disjoint_left.mp (h n i) hn hm
  · exact disjoint_left.mp (dj e) ((r n).inside i hn).1 ((s m).inside i hm).1

def observablePatchCounts {I : Type u} (μ : Measure X) (A : I→Set X)
    (F : ℕ→Set X) (E : Set X) : Set Cardinal.{u} :=
  {c | ∃ n : ℕ, μ (E∩F n)≠0 ∧ c=patchCount μ A (F n)}

def observablePatchTrackSizes {I : Type u} (μ : Measure X) (A : I→Set X)
    (E : Set X) : Set Cardinal.{u} :=
  {c | ∃ (T : Type u) (r : T→SlotRow μ A E),#T=c ∧ Pairwise (RowsDisjoint on r)}

/-- The attained min/max characterization for every positive test patch,
at all finite, countable and uncountable cardinals. This is the support
calculus underlying the printed half of local multiplicities. -/
theorem attained_local_slot_multiplicities {I : Type u} (μ : Measure X) [IsFiniteMeasure μ]
    (A : I→Set X) (mA : ∀ i,MeasurableSet (A i)) {E₀ : Set X} {E : Set X}
    (eE : μ E≠0) (mE : MeasurableSet E) (hEE₀ : E⊆E₀)
    (F : ℕ→Set X) (mF : ∀ n,MeasurableSet (F n))
    (cov : μ (E₀\⋃ n,F n)=0) (dj : Pairwise (Disjoint on F))
    (stab : ∀ n,StableCount μ A (F n)) :
    ∃ c,IsLeast (observablePatchCounts μ A F E) c ∧
      IsGreatest (observablePatchTrackSizes μ A E) c := by
  classical
  let D (n : ℕ) := E∩F n
  have mD (n : ℕ) : MeasurableSet (D n) := mE.inter (mF n)
  have sD (n : ℕ) : D n⊆E := inter_subset_left
  have bD : Pairwise (Disjoint on D) := fun _ _ hh=>(dj hh).mono inter_subset_right inter_subset_right
  have cD : μ (E\⋃ n,D n)=0 := by
    apply measure_mono_null _ cov
    intro x h
    exact ⟨hEE₀ h.1,fun hh=>by
      obtain ⟨n,hn⟩ := mem_iUnion.mp hh
      exact h.2 (mem_iUnion.mpr ⟨n,h.1,hn⟩)⟩
  have ne : (observablePatchCounts μ A F E).Nonempty := by
    by_contra! h
    have nv : μ (⋃ n,D n)=0 := measure_iUnion_null fun n=>by
      by_contra h'
      have he : patchCount μ A (F n)∈observablePatchCounts μ A F E := ⟨n,h',rfl⟩
      rw [h] at he
      exact he
    exact eE (measure_mono_null (fun x hx=>by
      by_cases h' : x∈⋃ n,D n
      · exact mem_union_right _ h'
      · exact mem_union_left _ ⟨hx,h'⟩) (measure_union_null cD nv))
  obtain ⟨c,⟨j,ej,rfl⟩,least⟩ := WellFounded.has_min wellFounded_lt (observablePatchCounts μ A F E) ne
  let c := patchCount μ A (F j)
  let T := c.ord.ToType
  have cT : #T=c := Cardinal.mk_ord_toType _
  have nr (n : ℕ) : ∃ r : T→SlotRow μ A (D n),Pairwise (RowsDisjoint on r) := by
    by_cases hn : μ (D n)=0
    · exact ⟨fun _=>SlotRow.nullRow μ A (D n) hn,fun _ _ _=>SlotRow.nullRow_disjoint μ A (D n) hn⟩
    · obtain ⟨Q,hQ,r,hr⟩ :=
        stable_count_tracks μ A mA (mD n) ((stab n).restrict inter_subset_right (mD n))
      have eq : patchCount μ A (D n)=patchCount μ A (F n) :=
        stab n _ inter_subset_right (mD n) hn
      have le : #T≤#Q := by
        rw [cT,hQ,eq]
        exact le_of_not_gt (least _ ⟨n,hn,rfl⟩)
      obtain ⟨d⟩ := (Cardinal.le_def T Q).1 le
      exact ⟨r∘d,fun _ _ huv=>hr (fun he=>huv (d.injective he))⟩
  choose r hr using nr
  let glued (t : T) : SlotRow μ A E := SlotRow.paste μ A D sD cD (fun n=>r n t) bD
  refine ⟨c,⟨⟨j,ej,rfl⟩,fun a ha=>le_of_not_gt (least a ha)⟩,
    ⟨⟨T,glued,cT,?_⟩,?_⟩⟩
  · intro s t hst
    exact SlotRow.paste_disjoint μ A D sD cD _ _ bD (fun n=>hr n hst)
  · rintro _ ⟨Q,q,rfl,hq⟩
    let d (t : Q) := (q t).restrict (sD j) (mD j)
    have sep : Pairwise (RowsDisjoint on d) := fun _ _ h=>SlotRow.restrict_disjoint (hq h) (sD j) (mD j)
    exact (slotTracks_cardinal_bound μ A ej d sep).trans_eq (stab j _ inter_subset_right (mD j) ej)

#print axioms attained_local_slot_multiplicities

def slotField {I : Type u} (μ : Measure X) (A : I→Set X) (F : ℕ→Set X) (x : X) :
    Cardinal.{u} := by
  classical
  exact if h : ∃ n : ℕ,x∈F n then patchCount μ A (F (Nat.find h)) else 0

theorem slotField_eq_of_mem {I : Type u} (μ : Measure X) (A : I→Set X) (F : ℕ→Set X)
    (dj : Pairwise (Disjoint on F)) {n : ℕ} {x : X} (hx : x∈F n) :
    slotField μ A F x=patchCount μ A (F n) := by
  classical
  have h : ∃ n : ℕ,x∈F n := ⟨n,hx⟩
  simp only [slotField,dite_eq_left h]
  have en : Nat.find h=n := by
    by_contra hc
    exact (disjoint_left.mp (dj hc)) (Nat.find_spec h) hx
  rw [en]

theorem slotField_range_countable {I : Type u} (μ : Measure X) (A : I→Set X) (F : ℕ→Set X) :
    (range (slotField μ A F)).Countable := by
  classical
  apply ((countable_range (fun n=>patchCount μ A (F n))).insert 0).mono
  rintro _ ⟨x,rfl⟩
  by_cases h : ∃ n : ℕ,x∈F n
  · rw [slotField,dite_eq_left h]
    exact mem_insert_of_mem _ (mem_range_self _)
  · rw [slotField,dite_eq_right h]
    exact mem_insert _ _

theorem slotField_measurable {I : Type u} (μ : Measure X) (A : I→Set X) (F : ℕ→Set X)
    (mF : ∀ n,MeasurableSet (F n)) (dj : Pairwise (Disjoint on F)) :
    @Measurable X Cardinal.{u} _ ⊤ (slotField μ A F) := by
  classical
  intro B _
  have e : (slotField μ A F) ⁻¹' B=
      (⋃ n : {n // patchCount μ A (F n)∈B},F n.1) ∪
        (if (0:Cardinal)∈B then (⋃ n,F n)ᶜ else ∅) := by
    ext x
    by_cases h : ∃ n : ℕ,x∈F n
    · obtain ⟨n,hx⟩ := h
      have z : ¬ x∈(⋃ n,F n)ᶜ := fun hn=>hn (mem_iUnion.mpr ⟨n,hx⟩)
      have ni : ¬ x∈(if (0:Cardinal)∈B then (⋃ n,F n)ᶜ else ∅) := by
        by_cases hb : (0:Cardinal)∈B
        · simpa only [ite_eq_left hb] using z
        · simp [hb]
      simp only [mem_preimage,mem_union,ni,or_false,slotField_eq_of_mem μ A F dj hx]
      constructor
      · intro hn
        exact mem_iUnion.mpr ⟨⟨n,hn⟩,hx⟩
      · intro hn
        obtain ⟨k,hk⟩ := mem_iUnion.mp hn
        have ek : k.1=n := by by_contra he; exact disjoint_left.mp (dj he) hk hx
        exact ek ▸ k.2
    · have nt : x∈(⋃ n,F n)ᶜ := fun hi=>h (mem_iUnion.mp hi)
      have nu : x∉⋃ n : {n // patchCount μ A (F n)∈B},F n.1 := fun hi=>by
        obtain ⟨n,hn⟩ := mem_iUnion.mp hi
        exact h ⟨n.1,hn⟩
      rw [mem_preimage,slotField,dite_eq_right h,mem_union]
      by_cases hb : (0:Cardinal)∈B
      · rw [ite_eq_left hb]
        exact iff_of_true hb (Or.inr nt)
      · rw [ite_eq_right hb,mem_empty_iff_false,or_false]
        exact iff_of_false hb nu
  rw [e]
  apply (MeasurableSet.iUnion fun n : {n // patchCount μ A (F n)∈B}=>mF n.1).union
  by_cases hb : (0:Cardinal)∈B
  · rw [ite_eq_left hb]
    exact (MeasurableSet.iUnion mF).compl
  · rw [ite_eq_right hb]
    exact MeasurableSet.empty

def admittedTrackSize {I : Type u} (μ : Measure X) (A : I→Set X) (E : Set X)
    (c : Cardinal.{u}) : Prop :=
  c∈observablePatchTrackSizes μ A E

theorem admittedTrackSize_downward {I : Type u} (μ : Measure X) (A : I→Set X) (E : Set X)
    {a b : Cardinal.{u}} (h : admittedTrackSize μ A E b) (le : a≤b) :
    admittedTrackSize μ A E a := by
  obtain ⟨J,r,rfl,hr⟩ := h
  let T := a.ord.ToType
  have e : #T=a := Cardinal.mk_ord_toType _
  have hl : #T≤#J := e.symm ▸ le
  obtain ⟨f⟩ := (Cardinal.le_def T J).1 hl
  exact ⟨T,r∘f,e,fun _ _ hn=>hr (fun he=>hn (f.injective he))⟩

theorem slot_field_maximal_threshold {I : Type u}
    (μ : Measure X) [IsFiniteMeasure μ] (A : I→Set X) (mA : ∀ i,MeasurableSet (A i))
    (F : ℕ→Set X) (mF : ∀ n,MeasurableSet (F n)) (dj : Pairwise (Disjoint on F))
    (cov : μ ((⋃ n,F n)ᶜ)=0) (stab : ∀ n,StableCount μ A (F n))
    {E : Set X} (mE : MeasurableSet E) (k : Cardinal.{u}) :
    admittedTrackSize μ A E k↔μ (E\{x | k≤slotField μ A F x})=0 := by
  classical
  by_cases hE : μ E=0
  · refine ⟨fun _=>measure_mono_null sdiff_subset hE,fun _=>?_⟩
    exact ⟨k.ord.ToType,fun _=>SlotRow.nullRow μ A E hE,Cardinal.mk_ord_toType _,
      fun _ _ _=>SlotRow.nullRow_disjoint μ A E hE⟩
  have eC : μ ((univ : Set X)\⋃ n,F n)=0 := by simpa only [compl_eq_univ_sdiff] using cov
  obtain ⟨c,least,most⟩ := attained_local_slot_multiplicities μ A mA hE mE
    (subset_univ _) F mF eC dj stab
  have eqA : admittedTrackSize μ A E k↔k≤c :=
    ⟨fun h=>most.2 h,fun h=>admittedTrackSize_downward μ A E most.1 h⟩
  have eqM : μ (E\{x | k≤slotField μ A F x})=0 ↔
      ∀ n, μ (E∩F n)≠0→k≤patchCount μ A (F n) := by
    constructor
    · intro hn n em
      by_contra! hk
      apply em
      apply measure_mono_null _ hn
      intro x hx
      exact ⟨hx.1,fun hi=>hk.not_ge ((slotField_eq_of_mem μ A F dj hx.2) ▸ hi)⟩
    · intro hh
      have en (n : ℕ) : μ ((E∩F n)\{x | k≤slotField μ A F x})=0 := by
        by_cases e : μ (E∩F n)=0
        · exact measure_mono_null sdiff_subset e
        · have dis : (E∩F n)\{x | k≤slotField μ A F x}=∅ := by
            ext x
            constructor
            · intro xh
              apply False.elim
              apply xh.2
              change k≤slotField μ A F x
              rw [slotField_eq_of_mem μ A F dj xh.1.2]
              exact hh n e
            · exact False.elim
          rw [dis]
          exact measure_empty
      refine measure_mono_null ?_ (measure_union_null cov (measure_iUnion_null en))
      intro x hx
      by_cases h : x∈⋃ n,F n
      · obtain ⟨n,hn⟩ := mem_iUnion.mp h
        exact mem_union_right _ (mem_iUnion.mpr ⟨n,⟨hx.1,hn⟩,hx.2⟩)
      · exact mem_union_left _ h
  rw [eqA,eqM]
  constructor
  · intro h n hn
    exact h.trans (least.2 ⟨n,hn,rfl⟩)
  · intro h
    obtain ⟨n,hn,rfl⟩ := least.1
    exact h n hn

#print axioms slotField_measurable
#print axioms slot_field_maximal_threshold

def CharacterizesTrackSizes {I : Type u} (μ : Measure X) (A : I→Set X)
    (b : X→Cardinal.{u}) : Prop :=
  ∀ E : Set X,MeasurableSet E→∀ k : Cardinal.{u},
    admittedTrackSize μ A E k ↔ μ (E\{x | k≤b x})=0

theorem field_track_sizes_unique {I : Type u} (μ : Measure X) (A : I→Set X)
    {b c : X→Cardinal.{u}} (mb : @Measurable X Cardinal.{u} _ ⊤ b)
    (mc : @Measurable X Cardinal.{u} _ ⊤ c) (cb : (range b).Countable) (cc : (range c).Countable)
    (hb : CharacterizesTrackSizes μ A b) (hc : CharacterizesTrackSizes μ A c) :
    b=ᵐ[μ] c := by
  classical
  let S := range b ×ˢ range c
  have hS : S.Countable := cb.prod cc
  let _ : Countable S := hS.to_subtype
  let D (z : S) := {x | b x=z.1.1 ∧ c x=z.1.2 ∧ z.1.1≠z.1.2}
  have mD (z : S) : MeasurableSet (D z) := by
    by_cases hz : z.1.1=z.1.2
    · have e : D z=∅ := by ext x; simp [D,hz]
      rw [e]
      exact MeasurableSet.empty
    · have e : D z=b ⁻¹' {z.1.1}∩c ⁻¹' {z.1.2} := by ext x; simp [D,hz]
      rw [e]
      exact (mb (by trivial)).inter (mc (by trivial))
  have nn (z : S) : μ (D z)=0 := by
    rcases lt_trichotomy z.1.1 z.1.2 with hab | hab | hab
    · have e : D z\{x | z.1.2≤c x}=∅ := by
        ext x
        simp only [mem_sdiff,mem_ofPred_eq,mem_empty_iff_false,iff_false]
        exact fun hx=>hx.2 (by rw [hx.1.2.1])
      have yes := (hc _ (mD z) z.1.2).2 (by rw [e]; exact measure_empty)
      have ho := (hb _ (mD z) z.1.2).1 yes
      refine measure_mono_null ?_ ho
      exact fun x hx=>⟨hx,fun hh=>hab.not_ge (show z.1.2≤z.1.1 from hx.1 ▸ hh)⟩
    · have e : D z=∅ := by ext x; simp [D,hab]
      rw [e]; exact measure_empty
    · have e : D z\{x | z.1.1≤b x}=∅ := by
        ext x
        simp only [mem_sdiff,mem_ofPred_eq,mem_empty_iff_false,iff_false]
        exact fun hx=>hx.2 (by rw [hx.1.1])
      have yes := (hb _ (mD z) z.1.1).2 (by rw [e]; exact measure_empty)
      have ho := (hc _ (mD z) z.1.1).1 yes
      refine measure_mono_null ?_ ho
      exact fun x hx=>⟨hx,fun hh=>hab.not_ge (show z.1.1≤z.1.2 from hx.2.1 ▸ hh)⟩
  apply ae_iff.mpr
  apply measure_mono_null _ (measure_iUnion_null nn)
  intro x hx
  exact mem_iUnion.mpr ⟨⟨(b x,c x),mem_range_self _,mem_range_self _⟩,rfl,rfl,hx⟩

/-- Complete observable cardinal field for one indexed bank of actual
base domains. The full product decomposition of an arbitrary generated
measure band is a separate theorem, not a premise hidden in this result. -/
theorem exact_base_slot_multiplicity_field {I : Type u} (μ : Measure X) [IsFiniteMeasure μ]
    (A : I→Set X) (mA : ∀ i,MeasurableSet (A i)) :
    ∃ b : X→Cardinal.{u}, @Measurable X Cardinal.{u} _ ⊤ b ∧
      (range b).Countable ∧ CharacterizesTrackSizes μ A b ∧
      ∀ c : X→Cardinal.{u}, @Measurable X Cardinal.{u} _ ⊤ c →
        (range c).Countable→CharacterizesTrackSizes μ A c→b=ᵐ[μ] c := by
  obtain ⟨F,mF,_,dj,cov,stab⟩ := stable_count_partition μ A univ MeasurableSet.univ
  have co : μ (⋃ n,F n)ᶜ=0 := by simpa only [compl_eq_univ_sdiff] using cov
  let b := slotField μ A F
  have mb : @Measurable X Cardinal.{u} _ ⊤ b := slotField_measurable μ A F mF dj
  have cb : (range b).Countable := slotField_range_countable μ A F
  have hb : CharacterizesTrackSizes μ A b :=
    fun _ mE k=>slot_field_maximal_threshold μ A mA F mF dj co stab mE k
  exact ⟨b,mb,cb,hb,fun _ mc cc hc=>field_track_sizes_unique μ A mb mc cb cc hb hc⟩

#print axioms exact_base_slot_multiplicity_field


open InvariantsUniversality.Transport.JointOptimalLaws (positive_density_carrier_controls_both)

/-- The positive part of one actual row in the presented product sum.
Each component is a law on the genuine physical base and that component's
own fibre, not a scalar occupancy vector. -/
structure ProductBandRow {I : Type u} (μ : Measure X) (A : I→Set X)
    (Z : I→Type*) [∀ i,MeasurableSpace (Z i)] (ν : ∀ i,Measure (Z i)) (E : Set X) where
  row : ∀ i,Measure (X×Z i)
  row_ac : ∀ i,row i≪(μ.restrict (A i)).prod (ν i)
  marked_total : Measure.sum (fun i=>(row i).map Prod.fst)=μ.restrict E

theorem ProductBandRow.row_finite {I : Type u} {μ : Measure X} [IsFiniteMeasure μ]
    {A : I→Set X} {Z : I→Type*} [∀ i,MeasurableSpace (Z i)] {ν : ∀ i,Measure (Z i)}
    {E : Set X} (r : ProductBandRow μ A Z ν E) (i : I) : IsFiniteMeasure (r.row i) := by
  have le : (r.row i).map Prod.fst≤μ.restrict E :=
    r.marked_total ▸ Measure.le_sum (fun j=>(r.row j).map Prod.fst) i
  constructor
  have h := (le univ).trans_lt (measure_lt_top _ _)
  simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] using h

def ProductRowsSingular {I : Type u} {μ : Measure X} {A : I→Set X}
    {Z : I→Type*} [∀ i,MeasurableSpace (Z i)] {ν : ∀ i,Measure (Z i)} {E : Set X}
    (r s : ProductBandRow μ A Z ν E) : Prop :=
  ∀ i,r.row i ⟂ₘ s.row i

theorem SlotRow.sum_base_restrictions {I : Type u} {μ : Measure X} {A : I→Set X}
    {E : Set X} (r : SlotRow μ A E) : Measure.sum (fun i=>μ.restrict (r.cell i))=μ.restrict E := by
  classical
  let V := ⋃ i : r.used,r.cell i.1
  let _ : Countable r.used := r.support_countable.to_subtype
  have he : V=(⋃ i,r.cell i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i.1,hi⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨i,x,hi⟩,hi⟩
  have Ve : V=ᵐ[μ] E := by
    have nv : μ (E\V)=0 := by rw [he]; exact r.full
    have le : V⊆E := fun x hx=>by
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact (r.inside i.1 hi).1
    have nn : ∀ᵐ x∂μ,x∉E\V := ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using nv)
    refine nn.mono ?_
    intro x hx
    apply propext
    exact ⟨fun hv=>le hv,fun h=>of_not_not fun h'=>hx ⟨h,h'⟩⟩
  rw [← Measure.restrict_congr_set Ve]
  have si : μ.restrict V=Measure.sum (fun i : r.used=>μ.restrict (r.cell i.1)) :=
    Measure.restrict_iUnion (fun _ _ hij=>r.separate (Subtype.coe_ne_coe.mpr hij))
      (fun i=>r.meas i.1)
  rw [si]
  ext W mW
  rw [Measure.sum_apply _ mW,Measure.sum_apply _ mW]
  symm
  apply tsum_subtype_eq_of_support_subset (s:=r.used) (f:=fun i : I=>(μ.restrict (r.cell i)) W)
  intro i hi
  apply Set.nonempty_iff_ne_empty.mpr
  intro he
  have hz : (μ.restrict (r.cell i)) W=0 := by rw [he,Measure.restrict_empty,Measure.coe_zero,Pi.zero_apply]
  exact hi hz

/-- Selected base cells give real physical product rows, preserving
the prescribed base marginal without auxiliary probability weight. -/
def SlotRow.toProductBandRow {I : Type u} {μ : Measure X} {A : I→Set X} {E : Set X}
    (r : SlotRow μ A E) (Z : I→Type*) [∀ i,MeasurableSpace (Z i)]
    (ν : ∀ i,Measure (Z i)) [∀ i,IsProbabilityMeasure (ν i)] : ProductBandRow μ A Z ν E where
  row i := (μ.restrict (r.cell i)).prod (ν i)
  row_ac i := Measure.absolutelyContinuous_of_le (Measure.prod_mono
    (Measure.restrict_mono ((r.inside i).trans inter_subset_right) le_rfl) le_rfl)
  marked_total := by
    simp only [Measure.map_fst_prod,measure_univ,one_smul]
    exact r.sum_base_restrictions

theorem SlotRow.toProductBandRow_singular {I : Type u} {μ : Measure X} {A : I→Set X} {E : Set X}
    {r s : SlotRow μ A E} (h : RowsDisjoint r s)
    (Z : I→Type*) [∀ i,MeasurableSpace (Z i)] (ν : ∀ i,Measure (Z i))
    [∀ i,IsProbabilityMeasure (ν i)] :
    ProductRowsSingular (r.toProductBandRow Z ν) (s.toProductBandRow Z ν) := by
  intro i
  let T : Set (X×Z i) := Prod.fst ⁻¹' (s.cell i)
  have mT : MeasurableSet T := measurable_fst (s.meas i)
  refine ⟨T,mT,?_,?_⟩
  · have hz : (μ.restrict (r.cell i)) (s.cell i)=0 := by
      rw [Measure.restrict_apply (s.meas i),disjoint_iff_inter_eq_empty.mp (h i).symm,measure_empty]
    exact (Measure.map_apply measurable_fst (s.meas i)).symm.trans
      (by simpa only [SlotRow.toProductBandRow,Measure.map_fst_prod,measure_univ,one_smul] using hz)
  · have hz : (μ.restrict (s.cell i)) (s.cell i)ᶜ=0 := by
      rw [Measure.restrict_apply (s.meas i).compl,compl_inter_self,measure_empty]
    exact (Measure.map_apply measurable_fst (s.meas i).compl).symm.trans
      (by simpa only [SlotRow.toProductBandRow,Measure.map_fst_prod,measure_univ,one_smul] using hz)

theorem countable_nonzero_singular_finite_bank {Z J : Type*} [MeasurableSpace Z]
    (T : Measure Z) [IsFiniteMeasure T] (r : J→Measure Z) (rif : ∀ j,IsFiniteMeasure (r j))
    (ac : ∀ j,r j≪T) (sep : Pairwise (fun i j=>r i ⟂ₘ r j)) :
    {j | r j≠0}.Countable := by
  classical
  choose D mD aD nD using fun j=>@positive_density_carrier_controls_both Z _ T (r j) _ (rif j) (ac j)
  have hDj : Pairwise (AEDisjoint T on D) := by
    intro i j hij
    change T (D i∩D j)=0
    let Q := T.restrict (D i∩D j)
    have aQ1 : Q≪r i := (Measure.absolutelyContinuous_of_le (Measure.restrict_mono inter_subset_left le_rfl)).trans (aD i)
    have aQ2 : Q≪r j := (Measure.absolutelyContinuous_of_le (Measure.restrict_mono inter_subset_right le_rfl)).trans (aD j)
    have sQ : Q ⟂ₘ r j := (sep hij).mono_ac aQ1 Measure.AbsolutelyContinuous.rfl
    have z : Q=0 := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular aQ2 sQ
    have he := congrArg (fun q : Measure Z=>q univ) z
    simpa only [Q,Measure.restrict_apply MeasurableSet.univ,univ_inter,Measure.coe_zero,Pi.zero_apply] using he
  have c := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top₀ T
    (fun j=>(mD j).nullMeasurableSet) hDj (measure_ne_top _ _)
  apply c.mono
  intro j h
  change 0<T (D j)
  apply pos_iff_ne_zero.mpr
  intro e
  apply h
  rw [← Measure.measure_univ_eq_zero,← Set.union_compl_self (D j)]
  exact measure_union_null ((ac j) e) (nD j)

theorem ProductBandRow.inactive_slot_zero {I : Type u} {μ : Measure X}
    {A : I→Set X} {Z : I→Type*} [∀ i,MeasurableSpace (Z i)] {ν : ∀ i,Measure (Z i)}
    [∀ i,IsProbabilityMeasure (ν i)] {E : Set X} (mE : MeasurableSet E)
    (mA : ∀ i,MeasurableSet (A i)) (r : ProductBandRow μ A Z ν E) {i : I}
    (hz : μ (E∩A i)=0) : r.row i=0 := by
  have le : (r.row i).map Prod.fst≤μ.restrict E :=
    r.marked_total ▸ Measure.le_sum (fun j=>(r.row j).map Prod.fst) i
  have nullA : r.row i (Prod.fst ⁻¹' (A i)ᶜ)=0 := by
    apply r.row_ac i
    rw [← Measure.map_apply measurable_fst (mA i).compl,Measure.map_fst_prod,measure_univ,
      one_smul,Measure.restrict_apply (mA i).compl,compl_inter_self,measure_empty]
  have nullE : r.row i (Prod.fst ⁻¹' Eᶜ)=0 := by
    rw [← Measure.map_apply measurable_fst mE.compl]
    exact le_antisymm ((le _).trans_eq (by rw
      [Measure.restrict_apply mE.compl,compl_inter_self,measure_empty])) zero_le
  have nullEA : r.row i (Prod.fst ⁻¹' (E∩A i))=0 := by
    rw [← Measure.map_apply measurable_fst (mE.inter (mA i))]
    have e : (μ.restrict E) (E∩A i)=0 := by
      rw [Measure.restrict_apply (mE.inter (mA i)),inter_assoc,inter_comm (A i),← inter_assoc,inter_self]
      exact hz
    exact le_antisymm ((le _).trans_eq e) zero_le
  rw [← Measure.measure_univ_eq_zero]
  have ee : (univ : Set (X×Z i))=(Prod.fst ⁻¹' (E∩A i))∪
      ((Prod.fst ⁻¹' Eᶜ)∪(Prod.fst ⁻¹' (A i)ᶜ)) := by
    ext z
    simp only [mem_univ,mem_union,mem_preimage,mem_inter_iff,mem_compl_iff, true_iff]
    tauto
  rw [ee]
  exact measure_union_null nullEA (measure_union_null nullE nullA)

theorem ProductBandRow.exists_positive_slot {I : Type u} {μ : Measure X}
    {A : I→Set X} {Z : I→Type*} [∀ i,MeasurableSpace (Z i)] {ν : ∀ i,Measure (Z i)}
    [∀ i,IsProbabilityMeasure (ν i)] {E : Set X} (mE : MeasurableSet E)
    (mA : ∀ i,MeasurableSet (A i)) (eE : μ E≠0) (r : ProductBandRow μ A Z ν E) :
    ∃ i : positiveSlots μ A E,r.row i.1≠0 := by
  have nev : ∃ i,r.row i≠0 := by
    by_contra! h
    apply eE
    have z : μ.restrict E=0 := by
      rw [← r.marked_total]
      simp [h]
    have e := congrArg (fun q : Measure X=>q univ) z
    simpa only [Measure.restrict_apply MeasurableSet.univ,univ_inter,Measure.coe_zero,Pi.zero_apply] using e
  obtain ⟨i,hi⟩ := nev
  exact ⟨⟨i,fun h=>hi (r.inactive_slot_zero mE mA h)⟩,hi⟩

#print axioms SlotRow.toProductBandRow
#print axioms SlotRow.toProductBandRow_singular
#print axioms countable_nonzero_singular_finite_bank
#print axioms ProductBandRow.exists_positive_slot

theorem product_rows_cardinal_bound_infinite {I T : Type u} (μ : Measure X) [IsFiniteMeasure μ]
    (A : I→Set X) (mA : ∀ i,MeasurableSet (A i)) {Z : I→Type*} [∀ i,MeasurableSpace (Z i)]
    (ν : ∀ i,Measure (Z i)) [∀ i,IsProbabilityMeasure (ν i)] {E : Set X}
    (mE : MeasurableSet E) (eE : μ E≠0) (hi : ℵ₀≤patchCount μ A E)
    (r : T→ProductBandRow μ A Z ν E) (sr : Pairwise (ProductRowsSingular on r)) :
    #T≤patchCount μ A E := by
  classical
  let J := positiveSlots μ A E
  choose f hf using (fun t=>(r t).exists_positive_slot mE mA eE)
  let _ : Nonempty J := Cardinal.mk_ne_zero_iff.mp ((Cardinal.aleph0_pos.trans_le hi).ne')
  let B (i : J) := {t : T | f t=i}
  have ct (i : J) : (B i).Countable := by
    have c := countable_nonzero_singular_finite_bank ((μ.restrict (A i.1)).prod (ν i.1))
      (fun t=>(r t).row i.1) (fun t=>(r t).row_finite _) (fun t=>(r t).row_ac _)
      (fun _ _ h=>sr h i.1)
    apply c.mono
    intro t ht
    change f t=i at ht
    exact ht ▸ hf t
  have e : (⋃ i,B i)=univ := by
    ext t
    simp only [mem_iUnion,mem_univ,iff_true]
    exact ⟨f t,rfl⟩
  change #T≤#J
  calc
    #T=#(⋃ i,B i) := by simp [e]
    _≤#J * ⨆ i,#(B i) := Cardinal.mk_iUnion_le B
    _≤#J*ℵ₀ := mul_le_mul' le_rfl (ciSup_le fun i=>Cardinal.le_aleph0_iff_set_countable.mpr (ct i))
    _=#J := Cardinal.mul_aleph0_eq hi

theorem product_project_singular_on_point {Z : Type*} [MeasurableSpace Z] [Subsingleton Z]
    {ρ τ : Measure (X×Z)} (h : ρ ⟂ₘ τ) :
    ρ.map Prod.fst ⟂ₘ τ.map Prod.fst := by
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · have eq : ρ=0 := Subsingleton.elim _ _
    rw [eq,Measure.map_zero]
    exact Measure.MutuallySingular.zero_left
  · let z : Z := Classical.choice hZ
    let e : X×Z ≃ᵐ X :=
      ⟨⟨Prod.fst,fun x=>(x,z),fun y=>Prod.ext rfl (Subsingleton.elim _ _),fun _=>rfl⟩,
        measurable_fst,measurable_id.prodMk measurable_const⟩
    exact e.measurableEmbedding.mutuallySingular_map h

theorem product_base_carriers_overlap_null {μ a b : Measure X} {D E : Set X}
    (_mD : MeasurableSet D) (_mE : MeasurableSet E) (aD : μ.restrict D≪a)
    (bE : μ.restrict E≪b) (hs : a ⟂ₘ b) :
    μ (D∩E)=0 := by
  let q := μ.restrict (D∩E)
  have qa : q≪a := (Measure.absolutelyContinuous_of_le (Measure.restrict_mono inter_subset_left le_rfl)).trans aD
  have qb : q≪b := (Measure.absolutelyContinuous_of_le (Measure.restrict_mono inter_subset_right le_rfl)).trans bE
  have q0 : q=0 := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular qb
    (hs.mono_ac qa Measure.AbsolutelyContinuous.rfl)
  have e := congrArg (fun r : Measure X=>r univ) q0
  simpa only [q,Measure.restrict_apply MeasurableSet.univ,univ_inter,Measure.coe_zero,Pi.zero_apply] using e

theorem product_rows_cardinal_bound_finite {I T : Type u} (μ : Measure X) [IsFiniteMeasure μ]
    (A : I→Set X) (mA : ∀ i,MeasurableSet (A i)) {Z : I→Type*} [∀ i,MeasurableSpace (Z i)]
    (ν : ∀ i,Measure (Z i)) [∀ i,IsProbabilityMeasure (ν i)] {E : Set X}
    (mE : MeasurableSet E) (eE : μ E≠0) (hf : patchCount μ A E<ℵ₀)
    (det : ∀ i∈positiveSlots μ A E,Subsingleton (Z i))
    (r : T→ProductBandRow μ A Z ν E) (sr : Pairwise (ProductRowsSingular on r)) :
    #T≤patchCount μ A E := by
  classical
  let J := positiveSlots μ A E
  change #T≤#J
  let _ : Finite J := Cardinal.mk_lt_aleph0_iff.1 hf
  let _ : Fintype J := Fintype.ofFinite J
  rw [Cardinal.mk_fintype (α:=J),← Cardinal.mk_univ (α:=T)]
  apply (Cardinal.mk_le_iff_forall_finset_subset_card_le (t:=(univ : Set T))).2
  intro S _
  let p (t : S) (i : J) := (((r t).row i.1).map Prod.fst)
  let _ (t : S) (i : J) : IsFiniteMeasure (p t i) := by
    let _ : IsFiniteMeasure ((r t).row i.1) := (r t).row_finite i.1
    dsimp only [p]; infer_instance
  have ac (t : S) (i : J) : p t i≪μ := by
    have h : p t i≤μ.restrict E :=
      (r t).marked_total ▸ Measure.le_sum (fun j=>((r t).row j).map Prod.fst) i.1
    exact Measure.absolutelyContinuous_of_le (h.trans Measure.restrict_le_self)
  choose C mC aC nC using (fun t i=>positive_density_carrier_controls_both μ (p t i) (ac t i))
  have cov (t : S) : μ (E\⋃ i : J,C t i)=0 := by
    let W := E\⋃ i : J,C t i
    have mW : MeasurableSet W := mE.diff (MeasurableSet.iUnion (mC t))
    have uE : μ W=(μ.restrict E) W := by
      rw [Measure.restrict_apply mW,inter_eq_left.mpr sdiff_subset]
    rw [uE,← (r t).marked_total,Measure.sum_apply _ mW,ENNReal.tsum_eq_zero]
    intro i
    by_cases hi : i∈J
    · let j : J := ⟨i,hi⟩
      exact measure_mono_null (fun x hx hy=>hx.2 (mem_iUnion.mpr ⟨j,hy⟩)) (nC t j)
    · rw [(r t).inactive_slot_zero mE mA (not_ne_iff.mp hi),Measure.map_zero]
      simp
  have no (t s : S) (hts : t≠s) (i : J) : μ (C t i∩C s i)=0 := by
    let _ : Subsingleton (Z i.1) := det i.1 i.2
    exact product_base_carriers_overlap_null (mC t i) (mC s i) (aC t i) (aC s i)
      (product_project_singular_on_point (sr (fun e=>hts (Subtype.ext e)) i.1))
  let U := ⋃ t : S,E\⋃ i : J,C t i
  let V := ⋃ t : S,⋃ s : {s : S // s≠t},⋃ i : J,C t i∩C s.1 i
  have u0 : μ U=0 := measure_iUnion_null cov
  have v0 : μ V=0 := measure_iUnion_null fun t=>measure_iUnion_null fun s=>
    measure_iUnion_null fun i=>no t s.1 s.2.symm i
  have h : (E\(U∪V)).Nonempty := by
    apply nonempty_of_measure_ne_zero
    rw [measure_sdiff_null' (measure_mono_null inter_subset_right (measure_union_null u0 v0))]
    exact eE
  obtain ⟨x,hx⟩ := h
  have ex (t : S) : ∃ i : J,x∈C t i := by
    apply mem_iUnion.mp
    by_contra nh
    exact hx.2 (mem_union_left _ (mem_iUnion.mpr ⟨t,hx.1,nh⟩))
  choose f hf using ex
  have inj : Injective f := by
    intro s t h
    by_contra e
    exact hx.2 (mem_union_right _ (mem_iUnion.mpr ⟨t,mem_iUnion.mpr
      ⟨⟨s,e⟩,mem_iUnion.mpr ⟨f t,hf t,h ▸ hf s⟩⟩⟩))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

#print axioms product_rows_cardinal_bound_infinite
#print axioms product_rows_cardinal_bound_finite

def ProductBandRow.cut {I : Type u} {μ : Measure X} {A : I→Set X}
    {Z : I→Type*} [∀ i,MeasurableSpace (Z i)] {ν : ∀ i,Measure (Z i)}
    {E D : Set X} (r : ProductBandRow μ A Z ν E) (h : D⊆E) (mD : MeasurableSet D) :
    ProductBandRow μ A Z ν D where
  row i := (r.row i).restrict (Prod.fst ⁻¹' D)
  row_ac i := (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans (r.row_ac i)
  marked_total := by
    simp_rw [← Measure.restrict_map measurable_fst mD]
    rw [← Measure.restrict_sum _ mD,r.marked_total,Measure.restrict_restrict mD,inter_eq_left.mpr h]

theorem ProductBandRow.cut_singular {I : Type u} {μ : Measure X} {A : I→Set X}
    {Z : I→Type*} [∀ i,MeasurableSpace (Z i)] {ν : ∀ i,Measure (Z i)}
    {E D : Set X} {r s : ProductBandRow μ A Z ν E}
    (hs : ProductRowsSingular r s) (h : D⊆E) (mD : MeasurableSet D) :
    ProductRowsSingular (r.cut h mD) (s.cut h mD) :=
  fun i=>(hs i).mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

def productRowSizes {I : Type u} (μ : Measure X) (A : I→Set X)
    (Z : I→Type*) [∀ i,MeasurableSpace (Z i)] (ν : ∀ i,Measure (Z i)) (E : Set X) :
    Set Cardinal.{u} :=
  {c | ∃ (T : Type u) (ρ : T→ProductBandRow μ A Z ν E),#T=c ∧
    Pairwise (ProductRowsSingular on ρ)}

def DiffuseCopiesRepeated {I : Type u} (A : I→Set X) (Z : I→Type*) : Prop :=
  ∀ i,¬Subsingleton (Z i)→∃ j : ℕ↪I,∀ n,A (j n)=A i

theorem repeated_copies_make_finite_slots_deterministic {I : Type u}
    (μ : Measure X) (A : I→Set X) (Z : I→Type*) (rep : DiffuseCopiesRepeated A Z)
    {E : Set X} (hfin : patchCount μ A E<ℵ₀) : ∀ i∈positiveSlots μ A E,Subsingleton (Z i) := by
  intro i hi
  by_contra h
  obtain ⟨j,hj⟩ := rep i h
  have a (n : ℕ) : j n∈positiveSlots μ A E := by
    change μ (E∩A (j n))≠0
    rw [hj n]
    exact hi
  let k (n : ℕ) : positiveSlots μ A E := ⟨j n,a n⟩
  let _ : Finite (positiveSlots μ A E) := Cardinal.mk_lt_aleph0_iff.1 hfin
  have fin : Finite ℕ := Finite.of_injective k (fun _ _ e=>j.injective (Subtype.ext_iff.mp e))
  let _ : Finite ℕ := fin
  exact not_finite ℕ

theorem product_row_size_iff_actual_tracks {I : Type u} (μ : Measure X) [IsFiniteMeasure μ]
    (A : I→Set X) (mA : ∀ i,MeasurableSet (A i))
    (Z : I→Type*) [∀ i,MeasurableSpace (Z i)] (ν : ∀ i,Measure (Z i))
    [∀ i,IsProbabilityMeasure (ν i)] (rep : DiffuseCopiesRepeated A Z)
    {E : Set X} (mE : MeasurableSet E) (k : Cardinal.{u}) :
    k∈productRowSizes μ A Z ν E↔admittedTrackSize μ A E k := by
  classical
  constructor
  · intro h
    by_cases eE : μ E=0
    · exact ⟨k.ord.ToType,fun _=>SlotRow.nullRow μ A E eE,Cardinal.mk_ord_toType _,
        fun _ _ _=>SlotRow.nullRow_disjoint μ A E eE⟩
    obtain ⟨F,mF,_,dj,cov,stab⟩ := stable_count_partition μ A E mE
    obtain ⟨c,least,most⟩ := attained_local_slot_multiplicities μ A mA eE mE subset_rfl F mF cov dj stab
    apply admittedTrackSize_downward μ A E most.1
    obtain ⟨j,hj,rfl⟩ := least.1
    obtain ⟨T,r,rfl,sr⟩ := h
    let D := E∩F j
    have mD : MeasurableSet D := mE.inter (mF j)
    let s (t : T) := (r t).cut (D:=D) inter_subset_left mD
    have hs : Pairwise (ProductRowsSingular on s) := fun _ _ h=>
      ProductBandRow.cut_singular (sr h) inter_subset_left mD
    have eq : patchCount μ A D=patchCount μ A (F j) := stab j _ inter_subset_right mD hj
    rw [← eq]
    rcases le_or_gt ℵ₀ (patchCount μ A D) with hinf | hfin
    · exact product_rows_cardinal_bound_infinite μ A mA ν mD hj hinf s hs
    · exact product_rows_cardinal_bound_finite μ A mA ν mD hj hfin
        (repeated_copies_make_finite_slots_deterministic μ A Z rep hfin) s hs
  · rintro ⟨T,r,rfl,hr⟩
    exact ⟨T,fun t=>(r t).toProductBandRow Z ν,rfl,
      fun _ _ h=>SlotRow.toProductBandRow_singular (hr h) Z ν⟩

/-- Exact measurable cardinal field for all actual marked rows of a
presented product band with the printed repeated positive-type slots. -/
theorem physical_product_bank_multiplicity_field {I : Type u} (μ : Measure X) [IsFiniteMeasure μ]
    (A : I→Set X) (mA : ∀ i,MeasurableSet (A i))
    (Z : I→Type*) [∀ i,MeasurableSpace (Z i)] (ν : ∀ i,Measure (Z i))
    [∀ i,IsProbabilityMeasure (ν i)] (rep : DiffuseCopiesRepeated A Z) :
    ∃ b : X→Cardinal.{u}, @Measurable X Cardinal.{u} _ ⊤ b ∧ (range b).Countable ∧
      ∀ E : Set X, MeasurableSet E→∀ k : Cardinal.{u},
        k∈productRowSizes μ A Z ν E↔μ (E\{x | k≤b x})=0 := by
  obtain ⟨b,mb,cb,hb,_⟩ := exact_base_slot_multiplicity_field μ A mA
  exact ⟨b,mb,cb,fun E mE k=>(product_row_size_iff_actual_tracks μ A mA Z ν rep mE k).trans (hb E mE k)⟩

#print axioms product_row_size_iff_actual_tracks
#print axioms physical_product_bank_multiplicity_field

#print axioms exists_positive_patch_stable_count
#print axioms stable_count_partition
end
end InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
open Set Function MeasureTheory
open scoped ENNReal
namespace InvariantsAndUniversality.MeasureGeometry.MarkedMatching
noncomputable section

variable {X I : Type*} [MeasurableSpace X]

/-- Physical separate countability for a diagonal base matching matrix.
Rows exist modulo the base null ideal; all listed disjointness is literal. -/
structure PartialMarkedMatrix (μ : Measure X) (E : Set X) (A : I→Set X) where
  cell : I→I→Set X
  measurable_cell : ∀ i j,MeasurableSet (cell i j)
  supported : ∀ i j,cell i j⊆E∩A j
  row_disjoint : ∀ i,Pairwise (Disjoint on cell i)
  column_disjoint : ∀ j,Pairwise (Disjoint on fun i=>cell i j)
  row_support : ∀ i,{j | (cell i j).Nonempty}.Countable
  column_support : ∀ j,{i | (cell i j).Nonempty}.Countable
  row_full : ∀ i,μ (E\⋃ j,cell i j)=0

structure FullMarkedMatrix (μ : Measure X) (E : Set X) (A : I→Set X)
    extends PartialMarkedMatrix μ E A where
  column_full : ∀ j,(⋃ i,cell i j)=E∩A j

/-- The physical countable iteration of the reciprocal band embedding
onto the coordinate with the same label. -/
def markedGate {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : PartialMarkedMatrix μ E A) : ℕ→I→Set X
  | 0 => fun i=>E\A i
  | n+1 => fun i=>⋃ j,markedGate D n j∩D.cell j i

theorem markedGate_subset {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : PartialMarkedMatrix μ E A) (n : ℕ) (i : I) : markedGate D n i⊆E := by
  cases n with
  | zero => exact sdiff_subset
  | succ n =>
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact (D.supported j i hj.2).1

theorem markedGate_measurable {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : PartialMarkedMatrix μ E A) (mE : MeasurableSet E) (mA : ∀ i,MeasurableSet (A i)) :
    ∀ n i,MeasurableSet (markedGate D n i) := by
  intro n
  induction n with
  | zero => exact fun i=>mE.diff (mA i)
  | succ n h =>
    intro i
    let J := {j | (D.cell j i).Nonempty}
    let _ : Countable J := (D.column_support i).to_subtype
    have e : markedGate D (n+1) i=⋃ j : J,markedGate D n j.1∩D.cell j.1 i := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨⟨j,x,hj.2⟩,hj⟩
      · intro hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨j.1,hj⟩
    rw [e]
    exact MeasurableSet.iUnion fun j=>(h j.1).inter (D.measurable_cell j.1 i)

def markedGateUnion {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : PartialMarkedMatrix μ E A) (i : I) : Set X := ⋃ n,markedGate D n i

theorem markedGateUnion_push {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : PartialMarkedMatrix μ E A) {i j : I} {x : X}
    (h : x∈markedGateUnion D i) (hD : x∈D.cell i j) : x∈markedGateUnion D j := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨n+1,mem_iUnion.mpr ⟨i,hn,hD⟩⟩

theorem markedGateUnion_pull {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : PartialMarkedMatrix μ E A) {j : I} {x : X}
    (h : x∈markedGateUnion D j) (hx : x∈A j) :
    ∃ i,x∈markedGateUnion D i ∧ x∈D.cell i j := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp h
  cases n with
  | zero => exact False.elim (hn.2 hx)
  | succ n =>
    obtain ⟨i,hi⟩ := mem_iUnion.mp hn
    exact ⟨i,mem_iUnion.mpr ⟨n,hi.1⟩,hi.2⟩

/-- A single physical measurable matching covers both sides, retaining
the original base cuts. Unlike choosing pointwise bijections, no
uncountable intersection across base fibres is used. -/
def completeMarkedMatrix {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : PartialMarkedMatrix μ E A) (mE : MeasurableSet E) (mA : ∀ i,MeasurableSet (A i)) :
    FullMarkedMatrix μ E A := by
  classical
  let G := markedGateUnion D
  let p (i j : I) := (G i∩D.cell i j)∪(if i=j then E\G i else ∅)
  have mG (i : I) : MeasurableSet (G i) := MeasurableSet.iUnion
    fun n=>markedGate_measurable D mE mA n i
  have Cg : ∀ i,E\G i⊆E∩A i := by
    intro i x hx
    refine ⟨hx.1,?_⟩
    by_contra he
    exact hx.2 (mem_iUnion.mpr ⟨0,hx.1,he⟩)
  have cells {i j : I} {x : X} (h : x∈p i j) :
      (x∈G i ∧ x∈D.cell i j)∨(i=j ∧ x∈E\G i) := by
    by_cases hij : i=j
    · exact h.elim Or.inl (fun he=>Or.inr ⟨hij,by simpa only [ite_eq_left hij] using he⟩)
    · exact h.elim Or.inl (fun he=>False.elim (by simp only [ite_eq_right hij,mem_empty_iff_false] at he))
  have rSupport (i : I) : {j | (p i j).Nonempty}.Countable :=
    ((D.row_support i).insert i).mono (by
      intro j hj
      obtain ⟨x,hx⟩ := hj
      rcases cells hx with hf | hb
      · exact mem_insert_of_mem _ ⟨x,hf.2⟩
      · exact hb.1 ▸ mem_insert _ _)
  have cSupport (j : I) : {i | (p i j).Nonempty}.Countable :=
    ((D.column_support j).insert j).mono (by
      intro i hi
      obtain ⟨x,hx⟩ := hi
      rcases cells hx with hf | hb
      · exact mem_insert_of_mem _ ⟨x,hf.2⟩
      · exact hb.1.symm ▸ mem_insert _ _)
  refine {
    cell := p
    measurable_cell := ?_
    supported := ?_
    row_disjoint := ?_
    column_disjoint := ?_
    row_support := rSupport
    column_support := cSupport
    row_full := ?_
    column_full := ?_ }
  · intro i j
    by_cases hij : i=j
    · simp only [p,ite_eq_left hij]
      exact ((mG i).inter (D.measurable_cell i j)).union (mE.diff (mG i))
    · simp only [p,ite_eq_right hij,union_empty]
      exact (mG i).inter (D.measurable_cell i j)
  · intro i j x hx
    exact (cells hx).elim (fun h=>D.supported i j h.2)
      (fun ⟨he,h⟩=>he ▸ Cg i h)
  · intro i j k ne
    apply disjoint_left.mpr
    intro x hj hk
    rcases cells hj with h | ⟨e,h⟩ <;> rcases cells hk with h' | ⟨e',h'⟩
    · exact disjoint_left.mp (D.row_disjoint i ne) h.2 h'.2
    · exact h'.2 h.1
    · exact h.2 h'.1
    · exact ne (e.symm.trans e')
  · intro j i k ne
    apply disjoint_left.mpr
    intro x hi hk
    rcases cells hi with h | ⟨e,h⟩ <;> rcases cells hk with h' | ⟨e',h'⟩
    · exact disjoint_left.mp (D.column_disjoint j ne) h.2 h'.2
    · apply h'.2
      exact e'.symm ▸ markedGateUnion_push D h.1 h.2
    · apply h.2
      exact e.symm ▸ markedGateUnion_push D h'.1 h'.2
    · exact ne (e.trans e'.symm)
  · intro i
    apply measure_mono_null _ (D.row_full i)
    intro x hx
    refine ⟨hx.1,?_⟩
    intro hu
    by_cases h : x∈G i
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hu
      exact hx.2 (mem_iUnion.mpr ⟨j,mem_union_left _ ⟨h,hj⟩⟩)
    · refine hx.2 (mem_iUnion.mpr ⟨i,mem_union_right _ ?_⟩)
      simpa only [ite_true] using (show x∈E\G i from ⟨hx.1,h⟩)
  · intro j
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact (cells hi).elim (fun h=>D.supported _ _ h.2)
        (fun ⟨e,h⟩=>e ▸ Cg i h)
    · intro hx
      by_cases h : x∈G j
      · obtain ⟨i,hi,hij⟩ := markedGateUnion_pull D h hx.2
        exact mem_iUnion.mpr ⟨i,mem_union_left _ ⟨hi,hij⟩⟩
      · refine mem_iUnion.mpr ⟨j,mem_union_right _ ?_⟩
        simpa only [ite_true] using (show x∈E\G j from ⟨hx.1,h⟩)


theorem sum_restrictions_of_countable_used {W J : Type*} [MeasurableSpace W]
    (ρ : Measure W) (B : J→Set W) (mB : ∀ j,MeasurableSet (B j))
    (dB : Pairwise (Disjoint on B)) (cB : {j | (B j).Nonempty}.Countable)
    (fB : ρ (⋃ j,B j)ᶜ=0) :
    Measure.sum (fun j=>ρ.restrict (B j))=ρ := by
  classical
  let J' := {j | (B j).Nonempty}
  have e : (⋃ j,B j)=⋃ j : J',B j.1 := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨j,x,hj⟩,hj⟩
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨j.1,hj⟩
  let _ : Countable J' := cB.to_subtype
  have hf : ρ.restrict (⋃ j,B j)=ρ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr fB)
  calc
    _=Measure.sum (fun j : J'=>ρ.restrict (B j.1)) := by
      ext C mC
      rw [Measure.sum_apply _ mC,Measure.sum_apply _ mC]
      symm
      apply tsum_subtype_eq_of_support_subset (s:=J') (f:=fun j : J=>(ρ.restrict (B j)) C)
      intro j hj
      apply Set.nonempty_iff_ne_empty.mpr
      intro he
      have hz : (ρ.restrict (B j)) C=0 := by
        rw [he,Measure.restrict_empty]
        simp
      exact hj hz
    _=ρ.restrict (⋃ j : J',B j.1) :=
      (Measure.restrict_iUnion (s:=fun j : J'=>B j.1)
        (fun _ _ hij=>dB (Subtype.coe_ne_coe.mpr hij)) (fun j=>mB j.1)).symm
    _=ρ := by rw [← e,hf]

theorem restr_sum_inter_unique {W J : Type*} [MeasurableSpace W]
    (B : J→Set W) (mB : ∀ j,MeasurableSet (B j))
    (dj : Pairwise (Disjoint on B)) (ρ : J→Measure W) (j : J) :
    (Measure.sum (fun i=>(ρ i).restrict (B i))).restrict (B j)=(ρ j).restrict (B j) := by
  classical
  rw [Measure.restrict_sum _ (mB j)]
  ext C mC
  rw [Measure.sum_apply _ mC,tsum_eq_single j]
  · rw [Measure.restrict_restrict (mB j),inter_self]
  · intro i hi
    rw [Measure.restrict_restrict (mB j),disjoint_iff_inter_eq_empty.mp (dj hi).symm,
      Measure.restrict_empty]
    simp

section FixedFibre

variable {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]

def MatrixPositiveBand (μ : Measure X) (A : I→Set X) (ν : Measure Z) :=
  {f : I→Measure (X×Z) // ∀ i,f i≪(μ.restrict (A i)).prod ν}

def pushMarked {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (r : I→Measure (X×Z)) (j : I) : Measure (X×Z) :=
  Measure.sum fun i=>(r i).restrict (Prod.fst ⁻¹' D.cell i j)

def pullMarked {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (r : I→Measure (X×Z)) (i : I) : Measure (X×Z) :=
  Measure.sum fun j=>(r j).restrict (Prod.fst ⁻¹' D.cell i j)

theorem marked_restrict_ac {μ : Measure X} [IsFiniteMeasure μ] {U V C : Set X}
    (ac : Measure (X×Z)) (h : ac≪(μ.restrict U).prod ν) (s : C⊆V)
    (mC : MeasurableSet C) :
    ac.restrict (Prod.fst ⁻¹' C)≪(μ.restrict V).prod ν := by
  refine (h.restrict (Prod.fst ⁻¹' C)).trans (Measure.absolutelyContinuous_of_le ?_)
  rw [show (Prod.fst ⁻¹' C : Set (X×Z))=C×ˢuniv by ext; simp,
    ← Measure.prod_restrict, Measure.restrict_univ,Measure.restrict_restrict mC]
  exact Measure.prod_mono (Measure.restrict_mono (inter_subset_left.trans s) le_rfl) le_rfl

def pushMarkedPositive {μ : Measure X} [IsFiniteMeasure μ] {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (r : MatrixPositiveBand μ (fun _ : I=>E) ν) :
    MatrixPositiveBand μ (fun i=>E∩A i) ν :=
  ⟨pushMarked D r.1,fun j=>Measure.absolutelyContinuous_sum_left
    fun i=>marked_restrict_ac ν (r.1 i) (r.2 i) (D.supported i j) (D.measurable_cell i j)⟩

def pullMarkedPositive {μ : Measure X} [IsFiniteMeasure μ] {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (r : MatrixPositiveBand μ (fun i=>E∩A i) ν) :
    MatrixPositiveBand μ (fun _ : I=>E) ν :=
  ⟨pullMarked D r.1,fun i=>Measure.absolutelyContinuous_sum_left fun j=>
    marked_restrict_ac ν (r.1 j) (r.2 j) ((D.supported i j).trans inter_subset_left)
      (D.measurable_cell i j)⟩

theorem sum_marked_row_restrictions {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (r : MatrixPositiveBand μ (fun _ : I=>E) ν)
    (i : I) :
    Measure.sum (fun j=>(r.1 i).restrict (Prod.fst ⁻¹' D.cell i j))=r.1 i := by
  apply sum_restrictions_of_countable_used (B:=fun j : I=>(Prod.fst : X×Z→X) ⁻¹' D.cell i j)
  · exact fun j=>measurable_fst (D.measurable_cell i j)
  · exact fun _ _ h=>(D.row_disjoint i h).preimage _
  · exact (D.row_support i).mono (fun j (hj : ((Prod.fst : X×Z→X) ⁻¹' D.cell i j).Nonempty)=>by
      obtain ⟨x,hx⟩ := hj
      exact ⟨x.1,hx⟩)
  · let J := {j | (D.cell i j).Nonempty}
    let _ : Countable J := (D.row_support i).to_subtype
    have e : (⋃ j,D.cell i j)=⋃ j : J,D.cell i j.1 := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨⟨j,x,hj⟩,hj⟩
      · intro hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨j.1,hj⟩
    have mU : MeasurableSet (⋃ j,D.cell i j) := by
      rw [e]
      exact MeasurableSet.iUnion fun j=>D.measurable_cell i j.1
    apply r.2 i
    rw [← preimage_iUnion,← preimage_compl,← Measure.map_apply measurable_fst mU.compl,
      Measure.map_fst_prod,measure_univ,one_smul,Measure.restrict_apply mU.compl,inter_comm]
    exact D.row_full i

theorem sum_marked_column_restrictions {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (mE : MeasurableSet E) (mA : ∀ i,MeasurableSet (A i))
    (r : MatrixPositiveBand μ (fun i=>E∩A i) ν) (j : I) :
    Measure.sum (fun i=>(r.1 j).restrict (Prod.fst ⁻¹' D.cell i j))=r.1 j := by
  apply sum_restrictions_of_countable_used (B:=fun i : I=>(Prod.fst : X×Z→X) ⁻¹' D.cell i j)
  · exact fun i=>measurable_fst (D.measurable_cell i j)
  · exact fun _ _ h=>(D.column_disjoint j h).preimage _
  · exact (D.column_support j).mono (fun i (hi : ((Prod.fst : X×Z→X) ⁻¹' D.cell i j).Nonempty)=>by
      obtain ⟨x,hx⟩ := hi
      exact ⟨x.1,hx⟩)
  · apply r.2 j
    rw [← preimage_iUnion,D.column_full,← preimage_compl,
      ← Measure.map_apply measurable_fst (mE.inter (mA j)).compl,
      Measure.map_fst_prod,measure_univ,one_smul,
      Measure.restrict_apply (mE.inter (mA j)).compl,compl_inter_self,measure_empty]

/-- Positive physical reindexing, to be extended by signed linearity.
Each inverse is checked against the actual countably additive law. -/
def markedPositiveReindex {μ : Measure X} [IsFiniteMeasure μ] {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (mE : MeasurableSet E) (mA : ∀ i,MeasurableSet (A i)) :
    MatrixPositiveBand μ (fun _ : I=>E) ν ≃ MatrixPositiveBand μ (fun i=>E∩A i) ν :=
  ⟨pushMarkedPositive ν D,pullMarkedPositive ν D,by
      intro r
      apply Subtype.ext
      funext i
      change Measure.sum (fun j=>(pushMarked D r.1 j).restrict
        (Prod.fst ⁻¹' D.cell i j))=r.1 i
      have e (j : I) : (pushMarked D r.1 j).restrict (Prod.fst ⁻¹' D.cell i j)=
          (r.1 i).restrict (Prod.fst ⁻¹' D.cell i j) :=
        restr_sum_inter_unique (fun k : I=>(Prod.fst : X×Z→X) ⁻¹' D.cell k j)
          (fun k=>measurable_fst (D.measurable_cell k j))
          (fun _ _ h=>(D.column_disjoint j h).preimage _) r.1 i
      simp only [e]
      exact sum_marked_row_restrictions ν D r i,
    by
      intro r
      apply Subtype.ext
      funext j
      change Measure.sum (fun i=>(pullMarked D r.1 i).restrict
        (Prod.fst ⁻¹' D.cell i j))=r.1 j
      have e (i : I) : (pullMarked D r.1 i).restrict (Prod.fst ⁻¹' D.cell i j)=
          (r.1 j).restrict (Prod.fst ⁻¹' D.cell i j) :=
        restr_sum_inter_unique (fun k : I=>(Prod.fst : X×Z→X) ⁻¹' D.cell i k)
          (fun k=>measurable_fst (D.measurable_cell i k))
          (fun _ _ h=>(D.row_disjoint i h).preimage _) r.1 j
      simp only [e]
      exact sum_marked_column_restrictions ν D mE mA r j⟩

#print axioms markedPositiveReindex

theorem pushMarked_le {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) {r s : I→Measure (X×Z)} (h : ∀ i,r i≤s i) :
    ∀ j,pushMarked D r j≤pushMarked D s j := by
  intro j
  apply Measure.le_iff.mpr
  intro C mC
  rw [pushMarked,pushMarked,Measure.sum_apply _ mC,Measure.sum_apply _ mC]
  exact ENNReal.tsum_le_tsum fun i=> (Measure.restrict_mono subset_rfl (h i)) C

theorem pullMarked_le {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) {r s : I→Measure (X×Z)} (h : ∀ i,r i≤s i) :
    ∀ j,pullMarked D r j≤pullMarked D s j := by
  intro j
  apply Measure.le_iff.mpr
  intro C mC
  rw [pullMarked,pullMarked,Measure.sum_apply _ mC,Measure.sum_apply _ mC]
  exact ENNReal.tsum_le_tsum fun i=> (Measure.restrict_mono subset_rfl (h i)) C

theorem pushMarked_add {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (r s : I→Measure (X×Z)) (j : I) :
    pushMarked D (r+s) j=pushMarked D r j+pushMarked D s j := by
  simp only [pushMarked,Pi.add_apply,Measure.restrict_add,Measure.sum_add_sum]

theorem pullMarked_add {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (r s : I→Measure (X×Z)) (j : I) :
    pullMarked D (r+s) j=pullMarked D r j+pullMarked D s j := by
  simp only [pullMarked,Pi.add_apply,Measure.restrict_add,Measure.sum_add_sum]

theorem sum_map_marked_product_fst (r : I→Measure (X×Z)) :
    (Measure.sum r).map Prod.fst=Measure.sum (fun i=>(r i).map Prod.fst) :=
  Measure.map_sum measurable_fst.aemeasurable

/-- The reindexing preserves the entire physical base law, not only
its total mass. In particular all original cuts keep their mass. -/
theorem pushMarked_preserves_base {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (r : MatrixPositiveBand μ (fun _ : I=>E) ν) :
    Measure.sum (fun j=>(pushMarked D r.1 j).map Prod.fst)=
      Measure.sum (fun i=>(r.1 i).map Prod.fst) := by
  simp only [pushMarked,sum_map_marked_product_fst]
  rw [Measure.sum_comm]
  simp only [← sum_map_marked_product_fst,sum_marked_row_restrictions ν D r]

theorem pullMarked_preserves_base {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (mE : MeasurableSet E) (mA : ∀ i,MeasurableSet (A i))
    (r : MatrixPositiveBand μ (fun i=>E∩A i) ν) :
    Measure.sum (fun i=>(pullMarked D r.1 i).map Prod.fst)=
      Measure.sum (fun j=>(r.1 j).map Prod.fst) := by
  simp only [pullMarked,sum_map_marked_product_fst]
  rw [Measure.sum_comm]
  simp only [← sum_map_marked_product_fst,sum_marked_column_restrictions ν D mE mA r]


theorem sum_restrict_eq_countable_support {W J : Type*} [MeasurableSpace W]
    (B : J→Set W) (r : J→Measure W) :
    Measure.sum (fun j=>(r j).restrict (B j))=
      Measure.sum (fun j : {j | (B j).Nonempty}=>(r j.1).restrict (B j.1)) := by
  classical
  ext C mC
  rw [Measure.sum_apply _ mC,Measure.sum_apply _ mC]
  symm
  apply tsum_subtype_eq_of_support_subset (f:=fun i : J=>(r i).restrict (B i) C)
  intro j hj
  apply Set.nonempty_iff_ne_empty.mpr
  intro he
  have hz : (r j).restrict (B j) C=0 := by rw [he,Measure.restrict_empty]; simp
  exact hj hz

theorem sum_restricted_pairs_singular {W J : Type*} [MeasurableSpace W]
    (B : J→Set W) (mB : ∀ j,MeasurableSet (B j))
    (dB : Pairwise (Disjoint on B)) (cB : {j | (B j).Nonempty}.Countable)
    (r s : J→Measure W) (hs : ∀ j,r j ⟂ₘ s j) :
    (Measure.sum fun j=>(r j).restrict (B j)) ⟂ₘ (Measure.sum fun j=>(s j).restrict (B j)) := by
  classical
  let J' := {j | (B j).Nonempty}
  let _ : Countable J' := cB.to_subtype
  rw [sum_restrict_eq_countable_support B r,sum_restrict_eq_countable_support B s]
  apply Measure.MutuallySingular.sum_left.2
  intro j
  apply Measure.MutuallySingular.sum_right.2
  intro k
  by_cases h : j.1=k.1
  · rw [h]
    exact (hs k.1).mono Measure.restrict_le_self Measure.restrict_le_self
  · refine ⟨B k.1,mB k.1,?_,?_⟩
    · rw [Measure.restrict_apply (mB k.1),disjoint_iff_inter_eq_empty.mp (dB h).symm,measure_empty]
    · rw [Measure.restrict_apply (mB k.1).compl,compl_inter_self,measure_empty]

theorem pushMarked_preserves_total {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (r : MatrixPositiveBand μ (fun _ : I=>E) ν) :
    Measure.sum (pushMarked D r.1)=Measure.sum r.1 := by
  change (Measure.sum fun j=>Measure.sum fun i=>(r.1 i).restrict (Prod.fst ⁻¹' D.cell i j))=Measure.sum r.1
  rw [Measure.sum_comm]
  simp only [sum_marked_row_restrictions ν D r]

theorem pullMarked_preserves_total {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (mE : MeasurableSet E) (mA : ∀ i,MeasurableSet (A i))
    (r : MatrixPositiveBand μ (fun i=>E∩A i) ν) :
    Measure.sum (pullMarked D r.1)=Measure.sum r.1 := by
  change (Measure.sum fun i=>Measure.sum fun j=>(r.1 j).restrict (Prod.fst ⁻¹' D.cell i j))=Measure.sum r.1
  rw [Measure.sum_comm]
  simp only [sum_marked_column_restrictions ν D mE mA r]

theorem pushMarked_singular {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) {r s : I→Measure (X×Z)} (hs : ∀ i,r i ⟂ₘ s i) :
    ∀ j,pushMarked D r j ⟂ₘ pushMarked D s j := by
  intro j
  exact sum_restricted_pairs_singular (fun i=>(Prod.fst : X×Z→X) ⁻¹' D.cell i j)
    (fun i=>measurable_fst (D.measurable_cell i j))
    (fun i k hk=>(D.column_disjoint j hk).preimage _)
    ((D.column_support j).mono fun _ h=>by obtain ⟨x,hx⟩ := h; exact ⟨x.1,hx⟩) r s hs

theorem pullMarked_singular {μ : Measure X} {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) {r s : I→Measure (X×Z)} (hs : ∀ i,r i ⟂ₘ s i) :
    ∀ j,pullMarked D r j ⟂ₘ pullMarked D s j := by
  intro i
  exact sum_restricted_pairs_singular (fun j=>(Prod.fst : X×Z→X) ⁻¹' D.cell i j)
    (fun j=>measurable_fst (D.measurable_cell i j))
    (fun j k hk=>(D.row_disjoint i hk).preimage _)
    ((D.row_support i).mono fun _ h=>by obtain ⟨x,hx⟩ := h; exact ⟨x.1,hx⟩) r s hs

open scoped MeasureTheory

/-- Literal finite-total signed vectors in the product bank. A Law with
nonzero mass on no individual label is not included by definition. -/
def MatrixSignedBand (μ : Measure X) (A : I→Set X) (ν : Measure Z) :=
  {f : I→SignedMeasure (X×Z) // (∀ i,(f i).totalVariation≪(μ.restrict (A i)).prod ν) ∧
    (Measure.sum fun i=>(f i).totalVariation) univ≠∞}

def MatrixSignedBand.pos {μ : Measure X} {A : I→Set X} {ν : Measure Z}
    (s : MatrixSignedBand μ A ν) : MatrixPositiveBand μ A ν :=
  ⟨fun i=>(s.1 i).toJordanDecomposition.posPart,fun i=>
    (Measure.absolutelyContinuous_of_le (Measure.le_add_right (le_refl _))).trans (s.2.1 i)⟩

def MatrixSignedBand.neg {μ : Measure X} {A : I→Set X} {ν : Measure Z}
    (s : MatrixSignedBand μ A ν) : MatrixPositiveBand μ A ν :=
  ⟨fun i=>(s.1 i).toJordanDecomposition.negPart,fun i=>
    (Measure.absolutelyContinuous_of_le (Measure.le_add_left (le_refl _))).trans (s.2.1 i)⟩

theorem MatrixSignedBand.sum_parts {μ : Measure X} {A : I→Set X} {ν : Measure Z}
    (s : MatrixSignedBand μ A ν) :
    (Measure.sum s.pos.1)+(Measure.sum s.neg.1)=Measure.sum (fun i=>(s.1 i).totalVariation) :=
  Measure.sum_add_sum _ _

def markedSignedFromJordan {μ : Measure X} {A : I→Set X} {ν : Measure Z}
    (p n : MatrixPositiveBand μ A ν) (fin : ((Measure.sum p.1)+(Measure.sum n.1)) univ≠∞)
    (sp : ∀ i,p.1 i ⟂ₘ n.1 i) : MatrixSignedBand μ A ν := by
  let L (i : I) : JordanDecomposition (X×Z) := by
    let _ : IsFiniteMeasure (p.1 i) := ⟨lt_top_iff_ne_top.mpr
      (ne_top_of_le_ne_top fin (((Measure.le_sum p.1 i) univ).trans (by
        rw [Measure.add_apply]
        exact le_self_add)))⟩
    let _ : IsFiniteMeasure (n.1 i) := ⟨lt_top_iff_ne_top.mpr
      (ne_top_of_le_ne_top fin (((Measure.le_sum n.1 i) univ).trans (by
        rw [Measure.add_apply]
        exact le_add_self)))⟩
    exact ⟨p.1 i,n.1 i,sp i⟩
  refine ⟨fun i=>(L i).toSignedMeasure,?_,?_⟩
  · intro i
    rw [SignedMeasure.totalVariation,JordanDecomposition.toJordanDecomposition_toSignedMeasure]
    exact (p.2 i).add_left (n.2 i)
  · change (Measure.sum (fun i=>(L i).toSignedMeasure.totalVariation)) univ≠∞
    simp only [SignedMeasure.totalVariation,JordanDecomposition.toJordanDecomposition_toSignedMeasure]
    change (Measure.sum (fun i=>p.1 i+n.1 i)) univ≠∞
    rw [← Measure.sum_add_sum]
    exact fin

theorem markedSignedFromJordan_pos {μ : Measure X} {A : I→Set X} {ν : Measure Z}
    (p n : MatrixPositiveBand μ A ν) (fin : ((Measure.sum p.1)+(Measure.sum n.1)) univ≠∞)
    (sp : ∀ i,p.1 i ⟂ₘ n.1 i) :
    (markedSignedFromJordan p n fin sp).pos=p := by
  apply Subtype.ext
  funext i
  exact congrArg JordanDecomposition.posPart (JordanDecomposition.toJordanDecomposition_toSignedMeasure _)

theorem markedSignedFromJordan_neg {μ : Measure X} {A : I→Set X} {ν : Measure Z}
    (p n : MatrixPositiveBand μ A ν) (fin : ((Measure.sum p.1)+(Measure.sum n.1)) univ≠∞)
    (sp : ∀ i,p.1 i ⟂ₘ n.1 i) :
    (markedSignedFromJordan p n fin sp).neg=n := by
  apply Subtype.ext
  funext i
  exact congrArg JordanDecomposition.negPart (JordanDecomposition.toJordanDecomposition_toSignedMeasure _)

theorem MatrixSignedBand.ext_Jordan {μ : Measure X} {A : I→Set X} {ν : Measure Z}
    {s t : MatrixSignedBand μ A ν} (hp : s.pos=t.pos) (hn : s.neg=t.neg) : s=t := by
  apply Subtype.ext
  funext i
  have j : (s.1 i).toJordanDecomposition=(t.1 i).toJordanDecomposition :=
    JordanDecomposition.ext (congrArg (fun f : MatrixPositiveBand μ A ν=>f.1 i) hp)
      (congrArg (fun f : MatrixPositiveBand μ A ν=>f.1 i) hn)
  simpa only [SignedMeasure.toSignedMeasure_toJordanDecomposition] using
    congrArg JordanDecomposition.toSignedMeasure j

def pushMarkedSigned {μ : Measure X} [IsFiniteMeasure μ] {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (r : MatrixSignedBand μ (fun _ : I=>E) ν) :
    MatrixSignedBand μ (fun j=>E∩A j) ν :=
  markedSignedFromJordan (pushMarkedPositive ν D r.pos) (pushMarkedPositive ν D r.neg)
    (by
      change ((Measure.sum (pushMarked D r.pos.1))+(Measure.sum (pushMarked D r.neg.1))) univ≠∞
      rw [pushMarked_preserves_total ν D r.pos,pushMarked_preserves_total ν D r.neg,r.sum_parts]
      exact r.2.2)
    (pushMarked_singular D (fun i=>(r.1 i).toJordanDecomposition.mutuallySingular))

def pullMarkedSigned {μ : Measure X} [IsFiniteMeasure μ] {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (mE : MeasurableSet E) (mA : ∀ i,MeasurableSet (A i))
    (r : MatrixSignedBand μ (fun j=>E∩A j) ν) :
    MatrixSignedBand μ (fun _ : I=>E) ν :=
  markedSignedFromJordan (pullMarkedPositive ν D r.pos) (pullMarkedPositive ν D r.neg)
    (by
      change ((Measure.sum (pullMarked D r.pos.1))+(Measure.sum (pullMarked D r.neg.1))) univ≠∞
      rw [pullMarked_preserves_total ν D mE mA r.pos,pullMarked_preserves_total ν D mE mA r.neg,r.sum_parts]
      exact r.2.2)
    (pullMarked_singular D (fun i=>(r.1 i).toJordanDecomposition.mutuallySingular))


theorem pushMarkedSigned_pos {μ : Measure X} [IsFiniteMeasure μ] {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (r : MatrixSignedBand μ (fun _ : I=>E) ν) :
    (pushMarkedSigned ν D r).pos=pushMarkedPositive ν D r.pos :=
  markedSignedFromJordan_pos _ _ _ _

theorem pushMarkedSigned_neg {μ : Measure X} [IsFiniteMeasure μ] {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (r : MatrixSignedBand μ (fun _ : I=>E) ν) :
    (pushMarkedSigned ν D r).neg=pushMarkedPositive ν D r.neg :=
  markedSignedFromJordan_neg _ _ _ _

theorem pullMarkedSigned_pos {μ : Measure X} [IsFiniteMeasure μ] {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (mE : MeasurableSet E) (mA : ∀ i,MeasurableSet (A i))
    (r : MatrixSignedBand μ (fun j=>E∩A j) ν) :
    (pullMarkedSigned ν D mE mA r).pos=pullMarkedPositive ν D r.pos :=
  markedSignedFromJordan_pos _ _ _ _

theorem pullMarkedSigned_neg {μ : Measure X} [IsFiniteMeasure μ] {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (mE : MeasurableSet E) (mA : ∀ i,MeasurableSet (A i))
    (r : MatrixSignedBand μ (fun j=>E∩A j) ν) :
    (pullMarkedSigned ν D mE mA r).neg=pullMarkedPositive ν D r.neg :=
  markedSignedFromJordan_neg _ _ _ _

/-- The actual signed bijection in the common fibre, with two positive
inverse directions. The two Jordan coordinates preserve their original
projected base laws separately. -/
def markedSignedReindex {μ : Measure X} [IsFiniteMeasure μ] {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (mE : MeasurableSet E) (mA : ∀ i,MeasurableSet (A i)) :
    MatrixSignedBand μ (fun _ : I=>E) ν ≃ MatrixSignedBand μ (fun i=>E∩A i) ν :=
  ⟨pushMarkedSigned ν D,pullMarkedSigned ν D mE mA,by
      intro r
      apply MatrixSignedBand.ext_Jordan
      · simp only [pullMarkedSigned_pos,pushMarkedSigned_pos]
        exact (markedPositiveReindex ν D mE mA).left_inv r.pos
      · simp only [pullMarkedSigned_neg,pushMarkedSigned_neg]
        exact (markedPositiveReindex ν D mE mA).left_inv r.neg,
    by
      intro r
      apply MatrixSignedBand.ext_Jordan
      · simp only [pullMarkedSigned_pos,pushMarkedSigned_pos]
        exact (markedPositiveReindex ν D mE mA).right_inv r.pos
      · simp only [pullMarkedSigned_neg,pushMarkedSigned_neg]
        exact (markedPositiveReindex ν D mE mA).right_inv r.neg⟩

theorem pushMarkedSigned_preserves_variation {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} {A : I→Set X} (D : FullMarkedMatrix μ E A)
    (r : MatrixSignedBand μ (fun _ : I=>E) ν) :
    Measure.sum (fun i=>((pushMarkedSigned ν D r).1 i).totalVariation)=
      Measure.sum (fun i=>(r.1 i).totalVariation) := by
  rw [← (pushMarkedSigned ν D r).sum_parts,← r.sum_parts]
  rw [pushMarkedSigned_pos,pushMarkedSigned_neg]
  change (Measure.sum (pushMarked D r.pos.1))+(Measure.sum (pushMarked D r.neg.1))=
    Measure.sum r.pos.1+Measure.sum r.neg.1
  rw [pushMarked_preserves_total ν D r.pos,pushMarked_preserves_total ν D r.neg]


theorem marked_signed_add_variation_le (s t : SignedMeasure (X×Z)) :
    (s+t).totalVariation≤s.totalVariation+t.totalVariation := by
  let as := s.toJordanDecomposition
  let at' := t.toJordanDecomposition
  have e : s+t=(as.posPart+at'.posPart).toSignedMeasure-
      (as.negPart+at'.negPart).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add,Measure.toSignedMeasure_add,← sub_add_sub_comm]
    exact congrArg₂ (·+·) (signed_eq_diff_parts s) (signed_eq_diff_parts t)
  have h : (s+t).totalVariation≤
      (as.posPart+at'.posPart)+(as.negPart+at'.negPart) := by
    rw [e,SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
      Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
      Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
    exact add_le_add Measure.sub_le Measure.sub_le
  exact h.trans_eq (by change _=(as.posPart+as.negPart)+(at'.posPart+at'.negPart); abel)

def MatrixSignedBand.add {μ : Measure X} {A : I→Set X} {ν : Measure Z}
    (s t : MatrixSignedBand μ A ν) : MatrixSignedBand μ A ν := by
  refine ⟨fun i=>s.1 i+t.1 i,?_,?_⟩
  · intro i
    exact (Measure.absolutelyContinuous_of_le (marked_signed_add_variation_le _ _)).trans
      ((s.2.1 i).add_left (t.2.1 i))
  · have le : Measure.sum (fun i=>(s.1 i+t.1 i).totalVariation)≤
        Measure.sum (fun i=>(s.1 i).totalVariation)+Measure.sum (fun i=>(t.1 i).totalVariation) := by
      rw [Measure.sum_add_sum]
      apply Measure.le_iff.mpr
      intro C mC
      simp only [Measure.sum_apply _ mC]
      exact ENNReal.tsum_le_tsum fun i=>(marked_signed_add_variation_le (s.1 i) (t.1 i)) C
    apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨s.2.2,t.2.2⟩)
    have h := le univ
    rw [Measure.add_apply] at h
    exact h

theorem markedPositiveSummand_finite_of_total {A : I→Set X} {μ : Measure X} {ν : Measure Z}
    (p : MatrixPositiveBand μ A ν) (h : (Measure.sum p.1) univ≠∞) (i : I) :
    IsFiniteMeasure (p.1 i) :=
  ⟨((Measure.le_sum p.1 i) univ).trans_lt (lt_top_iff_ne_top.mpr h)⟩

theorem MatrixSignedBand.pos_sum_finite {A : I→Set X} {μ : Measure X} {ν : Measure Z}
    (s : MatrixSignedBand μ A ν) : (Measure.sum s.pos.1) univ≠∞ := by
  have h := s.2.2
  rw [← s.sum_parts,Measure.add_apply,ENNReal.add_ne_top] at h
  exact h.1

theorem MatrixSignedBand.neg_sum_finite {A : I→Set X} {μ : Measure X} {ν : Measure Z}
    (s : MatrixSignedBand μ A ν) : (Measure.sum s.neg.1) univ≠∞ := by
  have h := s.2.2
  rw [← s.sum_parts,Measure.add_apply,ENNReal.add_ne_top] at h
  exact h.2

theorem pushMarkedSigned_add {μ : Measure X} [IsFiniteMeasure μ] {E : Set X} {A : I→Set X}
    (D : FullMarkedMatrix μ E A) (r s : MatrixSignedBand μ (fun _ : I=>E) ν) (j : I) :
    (pushMarkedSigned ν D (r.add s)).1 j=
      (pushMarkedSigned ν D r).1 j+(pushMarkedSigned ν D s).1 j := by
  let R := r.add s
  let p := R.pos
  let n := R.neg
  let u (i : I) := r.pos.1 i+s.pos.1 i
  let v (i : I) := r.neg.1 i+s.neg.1 i
  have e (i : I) : p.1 i+v i=u i+n.1 i := by
    let _ : IsFiniteMeasure (r.pos.1 i) := markedPositiveSummand_finite_of_total _ r.pos_sum_finite i
    let _ : IsFiniteMeasure (r.neg.1 i) := markedPositiveSummand_finite_of_total _ r.neg_sum_finite i
    let _ : IsFiniteMeasure (s.pos.1 i) := markedPositiveSummand_finite_of_total _ s.pos_sum_finite i
    let _ : IsFiniteMeasure (s.neg.1 i) := markedPositiveSummand_finite_of_total _ s.neg_sum_finite i
    let _ : IsFiniteMeasure (u i) := by dsimp [u,MatrixSignedBand.pos]; infer_instance
    let _ : IsFiniteMeasure (v i) := by dsimp [v,MatrixSignedBand.neg]; infer_instance
    let _ : IsFiniteMeasure (p.1 i) := markedPositiveSummand_finite_of_total p R.pos_sum_finite i
    let _ : IsFiniteMeasure (n.1 i) := markedPositiveSummand_finite_of_total n R.neg_sum_finite i
    apply finite_toSignedMeasure_injective
    rw [Measure.toSignedMeasure_add (p.1 i) (v i),Measure.toSignedMeasure_add (u i) (n.1 i)]
    apply sub_eq_sub_iff_add_eq_add.1
    have hh := signed_eq_diff_parts (R.1 i)
    change r.1 i+s.1 i=(p.1 i).toSignedMeasure-(n.1 i).toSignedMeasure at hh
    rw [← hh]
    change _=(r.pos.1 i+s.pos.1 i).toSignedMeasure-(r.neg.1 i+s.neg.1 i).toSignedMeasure
    rw [Measure.toSignedMeasure_add,Measure.toSignedMeasure_add,← sub_add_sub_comm]
    exact congrArg₂ (·+·) (signed_eq_diff_parts (r.1 i)) (signed_eq_diff_parts (s.1 i))
  have er : pushMarked D p.1 j+pushMarked D v j=pushMarked D u j+pushMarked D n.1 j := by
    rw [← pushMarked_add,← pushMarked_add,show p.1+v=u+n.1 from funext e]
  have er' : pushMarked D p.1 j+(pushMarked D r.neg.1 j+pushMarked D s.neg.1 j)=
      (pushMarked D r.pos.1 j+pushMarked D s.pos.1 j)+pushMarked D n.1 j := by
    have hu : pushMarked D u j=pushMarked D r.pos.1 j+pushMarked D s.pos.1 j :=
      pushMarked_add D _ _ _
    have hv : pushMarked D v j=pushMarked D r.neg.1 j+pushMarked D s.neg.1 j :=
      pushMarked_add D _ _ _
    exact (hu ▸ hv ▸ er)
  let Rp := pushMarkedPositive ν D p
  let Rn := pushMarkedPositive ν D n
  let rp := pushMarkedPositive ν D r.pos
  let rn := pushMarkedPositive ν D r.neg
  let sp := pushMarkedPositive ν D s.pos
  let sn := pushMarkedPositive ν D s.neg
  have hfin (t : MatrixPositiveBand μ (fun _ : I=>E) ν)
      (h : (Measure.sum t.1) univ≠∞) : IsFiniteMeasure ((pushMarkedPositive ν D t).1 j) :=
    markedPositiveSummand_finite_of_total _ (by
      change (Measure.sum (pushMarked D t.1)) univ≠∞
      rwa [pushMarked_preserves_total ν D t]) j
  let _ : IsFiniteMeasure (Rp.1 j) := hfin p R.pos_sum_finite
  let _ : IsFiniteMeasure (Rn.1 j) := hfin n R.neg_sum_finite
  let _ : IsFiniteMeasure (rp.1 j) := hfin r.pos r.pos_sum_finite
  let _ : IsFiniteMeasure (rn.1 j) := hfin r.neg r.neg_sum_finite
  let _ : IsFiniteMeasure (sp.1 j) := hfin s.pos s.pos_sum_finite
  let _ : IsFiniteMeasure (sn.1 j) := hfin s.neg s.neg_sum_finite
  have q : Rp.1 j+(rn.1 j+sn.1 j)=(rp.1 j+sp.1 j)+Rn.1 j := er'
  have qs := finite_signed_conversion_congr q
  simp only [Measure.toSignedMeasure_add] at qs
  have eqParts (t : MatrixSignedBand μ (fun _ : I=>E) ν)
      [IsFiniteMeasure ((pushMarkedPositive ν D t.pos).1 j)]
      [IsFiniteMeasure ((pushMarkedPositive ν D t.neg).1 j)] :
      (pushMarkedSigned ν D t).1 j=
        ((pushMarkedPositive ν D t.pos).1 j).toSignedMeasure-
        ((pushMarkedPositive ν D t.neg).1 j).toSignedMeasure :=
    (signed_eq_diff_parts ((pushMarkedSigned ν D t).1 j)).trans
      (congrArg₂ (·-·)
        (finite_signed_conversion_congr
          (congrArg (fun t : MatrixPositiveBand μ (fun i=>E∩A i) ν=>t.1 j) (pushMarkedSigned_pos ν D t)))
        (finite_signed_conversion_congr
          (congrArg (fun t : MatrixPositiveBand μ (fun i=>E∩A i) ν=>t.1 j) (pushMarkedSigned_neg ν D t))))
  have eR' : (pushMarkedSigned ν D R).1 j=(Rp.1 j).toSignedMeasure-(Rn.1 j).toSignedMeasure := eqParts R
  have er2 : (pushMarkedSigned ν D r).1 j=(rp.1 j).toSignedMeasure-(rn.1 j).toSignedMeasure := eqParts r
  have es2 : (pushMarkedSigned ν D s).1 j=(sp.1 j).toSignedMeasure-(sn.1 j).toSignedMeasure := eqParts s
  change (pushMarkedSigned ν D R).1 j=(pushMarkedSigned ν D r).1 j+(pushMarkedSigned ν D s).1 j
  rw [eR',er2,es2,sub_add_sub_comm]
  exact sub_eq_sub_iff_add_eq_add.2 qs

#print axioms pushMarkedSigned_add

#print axioms markedSignedReindex
#print axioms pushMarkedSigned_preserves_variation

#print axioms pushMarked_preserves_base
#print axioms pullMarked_preserves_base

end FixedFibre

#print axioms completeMarkedMatrix
end
end InvariantsAndUniversality.MeasureGeometry.MarkedMatching

open InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
open scoped ENNReal Cardinal

namespace InvariantsAndUniversality.MeasureGeometry.MarkedMatching
noncomputable section
universe u
open Set Function MeasureTheory

variable {X I : Type*} [MeasurableSpace X]

/-- Counts on a stable patch and the physical transversal bank supply
both halves of the canonical, marked fixed-fibre reindexing. -/
theorem stable_complete_marked_bank {I : Type u} (μ : Measure X) [IsFiniteMeasure μ]
    (A : I→Set X) (mA : ∀ i,MeasurableSet (A i)) {E : Set X} (mE : MeasurableSet E)
    (stable : StableCount μ A E) :
    Nonempty (FullMarkedMatrix μ E (fun j : positiveSlots μ A E=>A j.1)) := by
  classical
  obtain ⟨T,hT,r,hr⟩ := stable_count_tracks μ A mA mE stable
  let J := positiveSlots μ A E
  obtain ⟨e : T≃J⟩ := Cardinal.eq.mp hT
  let q (i : J) := r (e.symm i)
  have dq : Pairwise (RowsDisjoint on q) :=
    fun _ _ h=>hr (fun e'=>h (e.symm.injective e'))
  let C (i j : J) := if μ ((q i).cell j.1)=0 then ∅ else (q i).cell j.1
  have sC (i j : J) : C i j⊆(q i).cell j.1 := by
    by_cases h : μ ((q i).cell j.1)=0 <;> simp [C,h]
  have mC (i j : J) : MeasurableSet (C i j) := by
    by_cases h : μ ((q i).cell j.1)=0 <;> simp [C,h,(q i).meas]
  have hrow (i : J) : {j | (C i j).Nonempty}.Countable :=
    (((q i).support_countable).preimage Subtype.val_injective).mono
      (fun j h=>h.mono (sC i j))
  have hcol (j : J) : {i | (C i j).Nonempty}.Countable := by
    have ct := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top₀ μ
      (As:=fun i : J=>(q i).cell j.1) (fun i=>((q i).meas _).nullMeasurableSet)
      (fun _ _ h=>(dq h j.1).aedisjoint) (measure_ne_top _ _)
    apply ct.mono
    intro i hi
    change 0<μ ((q i).cell j.1)
    apply pos_iff_ne_zero.mpr
    intro hz
    change (C i j).Nonempty at hi
    simp only [C,ite_eq_left hz] at hi
    exact not_nonempty_empty hi
  have full (i : J) : μ (E\⋃ j,C i j)=0 := by
    let K := {j : J // j.1∈(q i).used ∧ μ ((q i).cell j.1)=0}
    let s : Set J := {j | j.1∈(q i).used}
    have sc : s.Countable := ((q i).support_countable).preimage Subtype.val_injective
    let _ : Countable K := (sc.mono (fun _ h=>h.1)).to_subtype
    let Bad := ⋃ j : K,(q i).cell j.1.1
    have bad0 : μ Bad=0 := measure_iUnion_null fun j=>j.2.2
    have e0 : μ (E\⋃ j : J,(q i).cell j.1)=0 := (q i).positive_slots_full
    refine measure_mono_null ?_ (measure_union_null e0 bad0)
    intro x hx
    by_cases hxold : x∈⋃ j : J,(q i).cell j.1
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hxold
      have hz : μ ((q i).cell j.1)=0 := by
        by_contra hn
        exact hx.2 (mem_iUnion.mpr ⟨j,by simpa only [C,ite_eq_right hn] using hj⟩)
      exact mem_union_right _ (mem_iUnion.mpr ⟨⟨j,⟨x,hj⟩,hz⟩,hj⟩)
    · exact mem_union_left _ ⟨hx.1,hxold⟩
  let partialMatrix : PartialMarkedMatrix μ E (fun j : J=>A j.1) := {
    cell := C
    measurable_cell := mC
    supported := fun i j=>(sC i j).trans ((q i).inside j.1)
    row_disjoint := fun i j k ne=>((q i).separate (Subtype.coe_ne_coe.mpr ne)).mono (sC i j) (sC i k)
    column_disjoint := fun j _ _ h=>(dq h j.1).mono (sC _ _) (sC _ _)
    row_support := hrow
    column_support := hcol
    row_full := full }
  exact ⟨completeMarkedMatrix partialMatrix mE (fun i=>mA i.1)⟩

theorem stable_product_stratum_signed_reindex {I : Type u} (μ : Measure X) [IsFiniteMeasure μ]
    (A : I→Set X) (mA : ∀ i,MeasurableSet (A i)) {E : Set X} (mE : MeasurableSet E)
    (stable : StableCount μ A E) {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] :
    ∃ re : MatrixSignedBand μ (fun _ : positiveSlots μ A E=>E) ν ≃
        MatrixSignedBand μ (fun j : positiveSlots μ A E=>E∩A j.1) ν,
      ∀ r,Measure.sum (fun i=>((re r).1 i).totalVariation)=
        Measure.sum (fun i=>(r.1 i).totalVariation) := by
  obtain ⟨D⟩ := stable_complete_marked_bank μ A mA mE stable
  exact ⟨markedSignedReindex ν D mE (fun j=>mA j.1),pushMarkedSigned_preserves_variation ν D⟩

#print axioms stable_product_stratum_signed_reindex
end
end InvariantsAndUniversality.MeasureGeometry.MarkedMatching
