import IUMarkedFreezeEThreeNotEOneStock

namespace InvariantsUniversality.MarkedFreeze

open Set Function Filter MeasureTheory TopologicalSpace
open JPCube (Cantor)
open scoped Topology

def replaceRow (r : ℕ) (x : Matrix) (u : Cantor) : Matrix :=
  (splitCells r Bool).symm ((splitCells r Bool x).1,u)

theorem continuous_replaceRow (r : ℕ) : Continuous (fun p : Matrix × Cantor =>
    replaceRow r p.1 p.2) :=
  (splitCells r Bool).symm.continuous.comp
    ((continuous_fst.comp ((splitCells r Bool).continuous.comp continuous_fst)).prodMk continuous_snd)

theorem replaceRow_at (r : ℕ) (x : Matrix) (u : Cantor) : replaceRow r x u r = u := by
  funext d
  simp [replaceRow,splitCells]

theorem replaceRow_off (r j : ℕ) (hj : j ≠ r) (x : Matrix) (u : Cantor) :
    replaceRow r x u j = x j := by
  funext d
  simp [replaceRow,splitCells,hj]

theorem replaceRow_splice (r : ℕ) (o : OffCells r → Bool) (u t : Cantor) :
    replaceRow r ((splitCells r Bool).symm (o,u)) t = (splitCells r Bool).symm (o,t) := by
  simp [replaceRow]

theorem eOne_oneRow (r : ℕ) (x : Matrix) (u : Cantor) : EOne x (replaceRow r x u) :=
  ⟨r+1,fun j hj => (replaceRow_off r j (by omega) x u).symm⟩

theorem continuous_read_subtype {f : Matrix → Matrix} {C : Set Matrix}
    {U : ℕ → ℕ → Bool → Set Matrix} (hU : ∀ j d b, IsOpen (U j d b))
    (hr : ∀ x ∈ C, ∀ j d b, f x j d = b ↔ x ∈ U j d b) (j : ℕ) :
    Continuous (fun x : C => f x.val j) := by
  apply continuous_pi
  intro d
  apply continuous_discrete_rng.mpr
  intro b
  have h : (fun x : C => f x.val j d) ⁻¹' {b} = Subtype.val ⁻¹' U j d b := by
    ext x
    exact hr x.val x.property j d b
  rw [h]
  exact (hU j d b).preimage continuous_subtype_val

def StableRead (f : Matrix → Matrix) (C : Set Matrix) (r i : ℕ) (x : Matrix) : Prop :=
  ∃ V : Set Cantor, IsOpen V ∧ x r ∈ V ∧
    ∀ u ∈ V, replaceRow r x u ∈ C → f (replaceRow r x u) i = f x i

theorem stableRead_baire {f : Matrix → Matrix} (hf : Measurable f) {C : Set Matrix}
    (hC : MeasurableSet C) (r i : ℕ) :
    BaireMeasurableSet {x | StableRead f C r i x} := by
  classical
  let : PolishSpace Matrix := (PolishSpace.mk : PolishSpace (ℕ → ℕ → Bool))
  let : PolishSpace Cantor := (PolishSpace.mk : PolishSpace (ℕ → Bool))
  let W := countableBasis Cantor
  have hBasis := isBasis_countableBasis Cantor
  let bad (V : Set Cantor) := Prod.fst '' {p : Matrix × Cantor |
    p.2 ∈ V ∧ replaceRow r p.1 p.2 ∈ C ∧ f (replaceRow r p.1 p.2) i ≠ f p.1 i}
  have hBad {V : Set Cantor} (hV : IsOpen V) : BaireMeasurableSet (bad V) := by
    have ho : Measurable (fun p : Matrix × Cantor => replaceRow r p.1 p.2) :=
      (continuous_replaceRow r).measurable
    have h1 : Measurable (fun p : Matrix × Cantor => f (replaceRow r p.1 p.2) i) :=
      (measurable_pi_apply i).comp (hf.comp ho)
    have h2 : Measurable (fun p : Matrix × Cantor => f p.1 i) :=
      (measurable_pi_apply i).comp (hf.comp measurable_fst)
    have hm : MeasurableSet {p : Matrix × Cantor |
        p.2 ∈ V ∧ replaceRow r p.1 p.2 ∈ C ∧ f (replaceRow r p.1 p.2) i ≠ f p.1 i} :=
      (hV.measurableSet.preimage measurable_snd).inter ((hC.preimage ho).inter
        (measurableSet_eq_fun h1 h2).compl)
    exact Chapter4.AnalyticBaire.analytic_baire (hm.analyticSet.image_of_continuous continuous_fst)
  have hEq : {x | StableRead f C r i x} =
      ⋃ V ∈ W, ((fun x : Matrix => x r) ⁻¹' V) ∩ (bad V)ᶜ := by
    ext x
    constructor
    · rintro ⟨V,hV,hx,hR⟩
      obtain ⟨A,hA,ha,hSub⟩ := hBasis.exists_subset_of_mem_open hx hV
      refine mem_biUnion hA ⟨ha,?_⟩
      rintro ⟨⟨a,u⟩,⟨hu,huC,huN⟩,rfl⟩
      exact huN (hR u (hSub hu) huC)
    · intro hx
      simp only [mem_iUnion] at hx
      obtain ⟨V,hV,h⟩ := hx
      refine ⟨V,hBasis.isOpen hV,h.1,?_⟩
      intro u hu huC
      by_contra hn
      exact h.2 ⟨(x,u),⟨hu,huC,hn⟩,rfl⟩
  rw [hEq]
  exact BaireMeasurableSet.biUnion (countable_countableBasis Cantor)
    fun V hV => ((hBasis.isOpen hV).preimage (continuous_apply r)).baireMeasurableSet.inter
      (hBad (hBasis.isOpen hV)).compl

theorem stableRead_residual {f : Matrix → Matrix} (hf : Measurable f)
    (hHom : ∀ x y, EOne x y → range (f x) = range (f y)) {C : Set Matrix}
    (hC : IsGδ C) (hCd : Dense C) (hCont : ∀ i, Continuous (fun x : C => f x.val i))
    (r i : ℕ) : {x | StableRead f C r i x} ∈ residual Matrix := by
  classical
  let e := (splitCells r Bool).symm
  have hBP := (stableRead_baire hf hC.measurableSet r i).preimage e.continuous e.isOpenMap
  have hRaw := residual_preimage_open e.continuous e.isOpenMap (residual_of_dense_Gδ hC hCd)
  have H : e ⁻¹' {x | StableRead f C r i x} ∈ residual ((OffCells r → Bool) × Cantor) := by
    apply (BaireMeasurableSet.eventually_eventually_left_iff_mem_residual hBP).mp
    filter_upwards [TauCeti.eventually_eventually_left_of_mem_residual hRaw] with o ho
    let C' := {u : Cantor | e (o,u) ∈ C}
    have hC' : IsGδ C' := hC.preimage (e.continuous.comp (continuous_const.prodMk continuous_id))
    have hCr : C' ∈ residual Cantor := ho
    have hC'd := dense_of_mem_residual hCr
    obtain ⟨z,hz⟩ := hC'd.nonempty
    let g : C' → Cantor := fun u => f (e (o,u.val)) i
    let zmap : C' → C := fun u => ⟨e (o,u.val),u.property⟩
    have hzmap : Continuous zmap :=
      (e.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk
        (fun u => u.property)
    have hg : Continuous g := (hCont i).comp hzmap
    have hcl (n : ℕ) : ∃ K : Set Cantor, IsClosed K ∧
        Subtype.val ⁻¹' K = {u : C' | g u = f (e (o,z)) n} :=
      isClosed_induced_iff.mp (isClosed_eq hg continuous_const)
    choose K hK hKe using hcl
    have hCov : C' ⊆ ⋃ n, K n := by
      intro u hu
      have hEq : EOne (e (o,z)) (e (o,u)) := by
        have h := eOne_oneRow r (e (o,z)) u
        change EOne ((splitCells r Bool).symm (o,z)) ((splitCells r Bool).symm (o,u))
        rwa [replaceRow_splice] at h
      obtain ⟨n,hn⟩ : f (e (o,u)) i ∈ range (f (e (o,z))) := (hHom _ _ hEq).symm ▸ mem_range_self i
      have hU : (⟨u,hu⟩ : C') ∈ {v : C' | g v = f (e (o,z)) n} := hn.symm
      rw [← hKe n] at hU
      exact mem_iUnion.mpr ⟨n,hU⟩
    have hInt : (⋃ n, interior (K n)) ∈ residual Cantor :=
      residual_of_dense_open (isOpen_iUnion fun _ => isOpen_interior)
        (hC'.dense_iUnion_interior_of_closed hC'd hK hCov)
    filter_upwards [hCr,hInt] with u hu hi
    obtain ⟨n,hn⟩ := mem_iUnion.mp hi
    change StableRead f C r i (e (o,u))
    have hRow : e (o,u) r = u := by
      funext d
      simp [e,splitCells]
    refine ⟨interior (K n),isOpen_interior,hRow.symm ▸ hn,?_⟩
    intro t ht htC
    change replaceRow r ((splitCells r Bool).symm (o,u)) t ∈ C at htC
    rw [replaceRow_splice] at htC
    have hValue (v : C') (hv : v.val ∈ interior (K n)) : g v = f (e (o,z)) n := by
      have hV : v ∈ Subtype.val ⁻¹' K n := (show v.val ∈ K n from interior_subset hv)
      rwa [hKe n] at hV
    change f (replaceRow r ((splitCells r Bool).symm (o,u)) t) i = f (e (o,u)) i
    rw [replaceRow_splice]
    exact (hValue ⟨t,htC⟩ ht).trans (hValue ⟨u,hu⟩ hn).symm
  have H' := residual_preimage_open (splitCells r Bool).continuous (splitCells r Bool).isOpenMap H
  simpa only [preimage_preimage,Function.comp_def,e,Homeomorph.symm_apply_apply,preimage_id'] using H'

#print axioms stableRead_baire
#print axioms stableRead_residual
end InvariantsUniversality.MarkedFreeze

namespace InvariantsUniversality.MarkedFreeze

open Set Function Filter MeasureTheory TopologicalSpace
open JPCube (Cantor)
open scoped Topology

def GoodSection (r : ℕ) (A : Set Matrix) : Set Matrix :=
  {x | {u : Cantor | replaceRow r x u ∈ A} ∈ residual Cantor}

theorem goodSection_residual (r : ℕ) {A : Set Matrix} (hA : A ∈ residual Matrix) :
    GoodSection r A ∈ residual Matrix := by
  let e := (splitCells r Bool).symm
  have hP := residual_preimage_open e.continuous e.isOpenMap hA
  have hQ := TauCeti.eventually_eventually_left_of_mem_residual hP
  have h : (fun x : Matrix => (splitCells r Bool x).1) ⁻¹'
      {o | ∀ᶠ u in residual Cantor, e (o,u) ∈ A} ∈ residual Matrix :=
    residual_preimage_open (continuous_fst.comp (splitCells r Bool).continuous)
      (isOpenMap_fst.comp (splitCells r Bool).isOpenMap) hQ
  exact h

def sectionCoreStep (A : Set Matrix) : Set Matrix := A ∩ ⋂ r, GoodSection r A

def sectionCoreStage (A : Set Matrix) : ℕ → Set Matrix
  | 0 => A
  | n+1 => sectionCoreStep (sectionCoreStage A n)

def sectionCore (A : Set Matrix) : Set Matrix := ⋂ n, sectionCoreStage A n

theorem sectionCore_residual {A : Set Matrix} (hA : A ∈ residual Matrix) :
    sectionCore A ∈ residual Matrix := by
  have h (n : ℕ) : sectionCoreStage A n ∈ residual Matrix := by
    induction n with
    | zero => exact hA
    | succ n hn =>
        exact inter_mem hn (countable_iInter_mem.mpr fun r => goodSection_residual r hn)
  exact countable_iInter_mem.mpr h

theorem sectionCore_subset {A : Set Matrix} : sectionCore A ⊆ A :=
  iInter_subset _ 0

theorem sectionCore_good {A : Set Matrix} {x : Matrix} (hx : x ∈ sectionCore A) (r : ℕ) :
    ∀ᶠ u in residual Cantor, replaceRow r x u ∈ sectionCore A := by
  have h (n : ℕ) : ∀ᶠ u in residual Cantor, replaceRow r x u ∈ sectionCoreStage A n :=
    mem_iInter.mp (mem_iInter.mp hx (n+1)).2 r
  filter_upwards [eventually_countable_forall.mpr h] with u hu
  exact mem_iInter.mpr hu

theorem exists_finite_head {O : Set Matrix} (hO : IsOpen O) {x : Matrix} (hx : x ∈ O) :
    ∃ N : ℕ, ∀ y : Matrix, (∀ j < N, y j = x j) → y ∈ O := by
  obtain ⟨F,V,hV,hSub⟩ := isOpen_pi_iff.mp hO x hx
  obtain ⟨N,hN⟩ := F.bddAbove
  refine ⟨N+1,fun y h => hSub ?_⟩
  intro j hj
  rw [h j (Nat.lt_succ_of_le (hN hj))]
  exact (hV j hj).2

theorem finite_reads_open {f : Matrix → Matrix} {C : Set Matrix} {x : Matrix}
    (h : ∀ r i, StableRead f C r i x) (r B : ℕ) :
    ∃ V : Set Cantor, IsOpen V ∧ x r ∈ V ∧
      ∀ u ∈ V, replaceRow r x u ∈ C → ∀ i < B, f (replaceRow r x u) i = f x i := by
  choose V hV hxr hR using h r
  let O := ⋂ i ∈ (Finset.range B : Set ℕ), V i
  have hO : IsOpen O := (Finset.range B).finite_toSet.isOpen_biInter fun i _ => hV i
  refine ⟨O,hO,mem_iInter.mpr fun i => mem_iInter.mpr fun _ => hxr i,?_⟩
  intro u hu huC i hi
  exact hR i u (mem_iInter.mp (mem_iInter.mp hu i) (Finset.mem_range.mpr hi)) huC

structure AvoidStage (x : Matrix) (D : Set Matrix) where
  pt : Matrix
  good : pt ∈ D
  stop : ℕ
  readN : ℕ
  untouched : ∀ j ≥ stop, pt j = x j

structure AvoidNext (f : Matrix → Matrix) (x : Matrix) (D : Set Matrix)
    (O : ℕ → Set Matrix) (n : ℕ) (s t : AvoidStage x D) : Prop where
  grows : s.stop < t.stop
  readsGrow : s.readN ≤ t.readN
  frozen : ∀ j < s.stop, t.pt j = s.pt j
  frozenReads : ∀ i < s.readN, f t.pt i = f s.pt i
  newDifferent : ∃ j, n ≤ j ∧ j < t.stop ∧ t.pt j ≠ x j
  targets : ∀ y : Matrix, (∀ j < t.stop, y j = t.pt j) → y ∈ O n
  takeX : ∃ j < t.readN, f t.pt j = f x n
  takeY : n < t.readN ∧ f t.pt n ∈ range (f x)

theorem exists_avoidNext (f : Matrix → Matrix)
    (hHom : ∀ x y, EOne x y → range (f x) = range (f y))
    (x : Matrix) {C D : Set Matrix} (hDC : D ⊆ C)
    (hGood : ∀ a ∈ D, ∀ r i, StableRead f C r i a)
    (hSect : ∀ a ∈ D, ∀ r, ∀ᶠ u in residual Cantor, replaceRow r a u ∈ D)
    (O : ℕ → Set Matrix) (hO : ∀ n, IsOpen (O n)) (hDO : ∀ n, D ⊆ O n)
    (n : ℕ) (s : AvoidStage x D) : ∃ t, AvoidNext f x D O n s t := by
  let r := max n s.stop
  obtain ⟨V,hV,hPt,hStable⟩ := finite_reads_open (hGood _ s.good) r s.readN
  have hm : IsMeagre ({x r} : Set Cantor) :=
    (AnchorLookup.e0_class_meagre (x r)).mono (fun u hu => by
      have he : u = x r := hu
      subst u
      exact (CubeTrace.e0_iff_eventual _ _).mpr ⟨0,fun _ _ => rfl⟩)
  obtain ⟨u,⟨hu,huNe⟩,huV⟩ :=
    (dense_of_mem_residual ((hSect _ s.good r).and hm)).exists_mem_open hV ⟨_,hPt⟩
  let t := replaceRow r s.pt u
  obtain ⟨k,hk⟩ := exists_finite_head (hO n) (hDO n hu)
  let K := max (r+1) k
  have hEqTail : ∀ j ≥ K, x j = t j := by
    intro j hj
    have hjr : j ≠ r := ne_of_gt ((Nat.lt_succ_self r).trans_le ((Nat.le_max_left _ _).trans hj))
    exact (s.untouched j ((Nat.le_max_right n s.stop).trans (le_of_lt ((Nat.lt_succ_self r).trans_le
      ((Nat.le_max_left _ _).trans hj))))).symm.trans (replaceRow_off r j hjr s.pt u).symm
  have hh := hHom x t ⟨K,hEqTail⟩
  obtain ⟨j,hj⟩ : f x n ∈ range (f t) := hh ▸ mem_range_self n
  let B := max s.readN (max (n+1) (j+1))
  refine ⟨⟨t,hu,K,B,fun i hi => (hEqTail i hi).symm⟩,?_⟩
  exact ⟨(Nat.le_max_right n s.stop).trans_lt ((Nat.lt_succ_self r).trans_le (Nat.le_max_left _ _)),
    Nat.le_max_left _ _,
    fun i hi => replaceRow_off r i (ne_of_lt (hi.trans_le (Nat.le_max_right _ _))) s.pt u,
    hStable u huV (hDC hu),
    ⟨r,Nat.le_max_left _ _, (Nat.lt_succ_self r).trans_le (Nat.le_max_left _ _), by
      change t r ≠ x r
      rw [show t r = u from replaceRow_at r s.pt u]
      exact fun he => huNe (mem_singleton_iff.mpr he)⟩,
    fun a ha => hk a (fun l hl => ha l (hl.trans_le (Nat.le_max_right _ _))),
    ⟨j,(Nat.lt_succ_self j).trans_le ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)),hj⟩,
    ⟨(Nat.lt_succ_self n).trans_le ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)),
      hh.symm ▸ mem_range_self n⟩⟩

#print axioms sectionCore_good
#print axioms exists_avoidNext
end InvariantsUniversality.MarkedFreeze

namespace InvariantsUniversality.MarkedFreeze

open Set Function Filter MeasureTheory TopologicalSpace
open JPCube (Cantor)
open scoped Topology

noncomputable def avoidSeries {x : Matrix} {D : Set Matrix} {f : Matrix → Matrix}
    {O : ℕ → Set Matrix} (xD : x ∈ D)
    (step : ∀ n s, ∃ t, AvoidNext f x D O n s t) : ℕ → AvoidStage x D
  | 0 => ⟨x,xD,0,0,fun _ _ => rfl⟩
  | n+1 => Classical.choose (step n (avoidSeries xD step n))

theorem avoidSeries_step {x : Matrix} {D : Set Matrix} {f : Matrix → Matrix}
    {O : ℕ → Set Matrix} (xD : x ∈ D)
    (step : ∀ n s, ∃ t, AvoidNext f x D O n s t) (n : ℕ) :
    AvoidNext f x D O n (avoidSeries xD step n) (avoidSeries xD step (n+1)) :=
  Classical.choose_spec (step n (avoidSeries xD step n))

/-- The closed-read/mutual-enumeration argument proves exactly the rank-one
case needed in mr:kanovei-cone, without importing the stronger Polish-orbit theorem. -/
theorem eOne_not_countableRanges :
    ¬ ∃ f : Matrix → Matrix, Measurable f ∧
      ∀ x y, EOne x y ↔ range (f x) = range (f y) := by
  classical
  rintro ⟨f,hf,hRed⟩
  have hHom : ∀ x y, EOne x y → range (f x) = range (f y) :=
    fun x y => (hRed x y).mp
  obtain ⟨U,C₁,hU,hC₁,hRead⟩ := readable_category f hf
  obtain ⟨C,hSub,hCG,hCd⟩ := mem_residual.mp hC₁
  have hc (i : ℕ) : Continuous (fun x : C => f x.val i) :=
    continuous_read_subtype hU (fun x hx => hRead x (hSub hx)) i
  obtain ⟨O,hO,hOC⟩ := hCG.eq_iInter_nat
  let A := C ∩ {x | ∀ r i, StableRead f C r i x}
  let D := sectionCore A
  have hA : A ∈ residual Matrix := inter_mem (residual_of_dense_Gδ hCG hCd)
    (eventually_countable_forall.mpr fun r => eventually_countable_forall.mpr fun i =>
      stableRead_residual hf hHom hCG hCd hc r i)
  let : Nonempty Matrix := ⟨fun _ _ => false⟩
  obtain ⟨x,hx⟩ := (dense_of_mem_residual (sectionCore_residual hA)).nonempty
  have hDA : D ⊆ A := sectionCore_subset
  have hDC : D ⊆ C := fun _ h => (hDA h).1
  have hStep := exists_avoidNext f hHom x hDC (fun _ ha => (hDA ha).2)
    (fun _ ha => sectionCore_good ha) O hO (fun n _ h => mem_iInter.mp (hOC ▸ hDC h) n)
  let s := avoidSeries hx hStep
  have hS (n : ℕ) : AvoidNext f x D O n (s n) (s (n+1)) := avoidSeries_step hx hStep n
  have hMono : Monotone fun n => (s n).stop :=
    monotone_nat_of_le_succ fun n => (hS n).grows.le
  have hMonoR : Monotone fun n => (s n).readN :=
    monotone_nat_of_le_succ fun n => (hS n).readsGrow
  have hstop (n : ℕ) : n ≤ (s n).stop := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact ih.trans_lt (hS n).grows
  have hEq {m n : ℕ} (hmn : m ≤ n) {j : ℕ} (hj : j < (s m).stop) :
      (s n).pt j = (s m).pt j := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ((hS n).frozen j (hj.trans_le (hMono hn))).trans ih
  have hEqR {m n : ℕ} (hmn : m ≤ n) {i : ℕ} (hi : i < (s m).readN) :
      f (s n).pt i = f (s m).pt i := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ((hS n).frozenReads i (hi.trans_le (hMonoR hn))).trans ih
  let y : Matrix := fun j => (s (j+1)).pt j
  have hLim (m j : ℕ) (hj : j < (s m).stop) : y j = (s m).pt j := by
    change (s (j+1)).pt j = (s m).pt j
    rcases le_total m (j+1) with h | h
    · exact hEq h hj
    · exact (hEq h ((Nat.lt_succ_self j).trans_le (hstop (j+1)))).symm
  have hy : y ∈ C := hOC.symm ▸ mem_iInter.mpr (fun n => (hS n).targets y (hLim (n+1)))
  have hLimR (m i : ℕ) (hi : i < (s m).readN) : f y i = f (s m).pt i := by
    funext d
    let b := f y i d
    have hyU : y ∈ U i d b := (hRead y (hSub hy) i d b).mp rfl
    obtain ⟨L,hL⟩ := exists_finite_head (hU i d b) hyU
    let n := max m L
    have hN : (s n).pt ∈ U i d b := hL _ (fun j hj => (hLim n j
      (hj.trans_le ((Nat.le_max_right m L).trans (hstop n)))).symm)
    have hb : f (s n).pt i d = b := (hRead _ (hSub (hDC (s n).good)) i d b).mpr hN
    have he := congrFun (hEqR (Nat.le_max_left m L) hi) d
    exact hb.symm.trans he
  have hRange : range (f x) = range (f y) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,hj,hVal⟩ := (hS i).takeX
      exact ⟨j,(hLimR (i+1) j hj).trans hVal⟩
    · rintro ⟨i,rfl⟩
      rw [hLimR (i+1) i (hS i).takeY.1]
      exact (hS i).takeY.2
  obtain ⟨n,hn⟩ := (hRed _ _).mpr hRange
  obtain ⟨j,hj,hjStop,hjNe⟩ := (hS n).newDifferent
  exact hjNe ((hLim (n+1) j hjStop).symm.trans (hn j hj).symm)

#print axioms eOne_not_countableRanges
end InvariantsUniversality.MarkedFreeze
