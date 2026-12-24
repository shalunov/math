module
public import LocalMultiplicityIntegrated

@[expose] public section
open Set Function MeasureTheory
open scoped Cardinal
namespace InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity

noncomputable section
universe u
variable {Y : Type*} [MeasurableSpace Y] {J : Type u}

/-- Cumulative host slots with enough intrinsic type for the request. -/
abbrev CumulativeSlot (τ : J→Cardinal.{u}) (κ : Cardinal.{u}) :=
  {i : J // κ≤τ i}

def cumulativeCount (μ : Measure Y) (A : J→Set Y) (τ : J→Cardinal.{u})
    (E : Set Y) (κ : Cardinal.{u}) : Cardinal.{u} :=
  patchCount μ (fun j : CumulativeSlot τ κ=>A j.1) E

def StableAllTailCounts (μ : Measure Y) (A : J→Set Y) (τ : J→Cardinal.{u}) (E : Set Y) : Prop :=
  ∀ κ,StableCount μ (fun j : CumulativeSlot τ κ=>A j.1) E

theorem cumulativeCount_antitone (μ : Measure Y) (A : J→Set Y) (τ : J→Cardinal.{u})
    (E : Set Y) : Antitone (cumulativeCount μ A τ E) := by
  intro κ l h
  change #(positiveSlots μ (fun j : CumulativeSlot τ l=>A j.1) E)≤
    #(positiveSlots μ (fun j : CumulativeSlot τ κ=>A j.1) E)
  let f (j : positiveSlots μ (fun j : CumulativeSlot τ l=>A j.1) E) :
      positiveSlots μ (fun j : CumulativeSlot τ κ=>A j.1) E :=
    ⟨⟨j.1.1,h.trans j.1.2⟩,j.2⟩
  exact Cardinal.mk_le_of_injective (f := f) (fun _ _ e=>Subtype.ext (Subtype.ext
    (congrArg (fun j : positiveSlots μ (fun j : CumulativeSlot τ κ=>A j.1) E=>j.1.1) e)))

theorem cumulativeCount_base_mono (μ : Measure Y) (A : J→Set Y) (τ : J→Cardinal.{u})
    (κ : Cardinal.{u}) : Monotone (fun E=>cumulativeCount μ A τ E κ) :=
  patchCount_mono μ _

theorem StableAllTailCounts.restrict {μ : Measure Y} {A : J→Set Y} {τ : J→Cardinal.{u}}
    {E D : Set Y} (h : StableAllTailCounts μ A τ E) (hl : D⊆E) (mD : MeasurableSet D) :
    StableAllTailCounts μ A τ D :=
  fun κ=>(h κ).restrict hl mD

/-- The well-founded step is on the last stabilized cardinal, not on
regularity of a threshold and not on the number of possible thresholds. -/
theorem exists_positive_simultaneously_stable_tail_patch (μ : Measure Y) (A : J→Set Y)
    (τ : J→Cardinal.{u}) (E : Set Y) (mE : MeasurableSet E) (pE : μ E≠0) :
    ∃ D⊆E,MeasurableSet D ∧ μ D≠0 ∧ StableAllTailCounts μ A τ D := by
  classical
  let through (E : Set Y) (κ : Cardinal.{u}) :=
    ∀ ξ≤κ,StableCount μ (fun j : CumulativeSlot τ ξ=>A j.1) E
  have main (c : Cardinal.{u}) : ∀ (E : Set Y) (κ : Cardinal.{u}),
      MeasurableSet E→μ E≠0→through E κ→cumulativeCount μ A τ E κ=c→
        ∃ D⊆E,MeasurableSet D ∧ μ D≠0 ∧ StableAllTailCounts μ A τ D := by
    refine @WellFounded.induction Cardinal.{u} (·<·) wellFounded_lt
      (fun c=>∀ (E : Set Y) (κ : Cardinal.{u}),MeasurableSet E→μ E≠0→through E κ→
        cumulativeCount μ A τ E κ=c→∃ D⊆E,MeasurableSet D ∧ μ D≠0 ∧ StableAllTailCounts μ A τ D) c ?_
    intro c IH E κ mE pE Hu hc
    by_cases he : StableAllTailCounts μ A τ E
    · exact ⟨E,subset_rfl,mE,pE,he⟩
    let bad := {ξ : Cardinal.{u} | ¬StableCount μ (fun j : CumulativeSlot τ ξ=>A j.1) E}
    have nb : bad.Nonempty := not_forall.mp he
    obtain ⟨ξ,hξ,min⟩ := WellFounded.has_min wellFounded_lt bad nb
    have hk : κ<ξ := lt_of_not_ge (fun hh=>hξ (Hu ξ hh))
    have hless : ∃ D⊆E,MeasurableSet D ∧ μ D≠0 ∧ cumulativeCount μ A τ D ξ<cumulativeCount μ A τ E ξ := by
      by_contra! hn
      apply hξ
      intro D hD mD pD
      exact le_antisymm (cumulativeCount_base_mono μ A τ ξ hD) (hn D hD mD pD)
    obtain ⟨D,hD,mD,pD,change_count⟩ := hless
    obtain ⟨U,hUD,mU,pU,sU⟩ := exists_positive_patch_stable_count μ
      (fun j : CumulativeSlot τ ξ=>A j.1) D mD pD
    have hUE := hUD.trans hD
    have st : through U ξ := by
      intro η hη
      rcases lt_or_eq_of_le hη with lt | rfl
      · have e : StableCount μ (fun j : CumulativeSlot τ η=>A j.1) E :=
          not_not.mp (fun hh=>min η hh lt)
        exact e.restrict hUE mU
      · exact sU
    have dec : cumulativeCount μ A τ U ξ<c := by
      rw [← hc]
      exact (((cumulativeCount_base_mono μ A τ ξ hUD).trans_lt change_count).trans_le
        (cumulativeCount_antitone μ A τ E hk.le))
    obtain ⟨V,hVU,mV,pV,sV⟩ := IH _ dec U ξ mU pU st rfl
    exact ⟨V,hVU.trans hUE,mV,pV,sV⟩
  obtain ⟨D,hD,mD,pD,hs⟩ := exists_positive_patch_stable_count μ
    (fun j : CumulativeSlot τ 0=>A j.1) E mE pE
  obtain ⟨U,hU,mU,pU,sU⟩ := main _ D 0 mD pD
    (fun ξ h=> (nonpos_iff_eq_zero.mp h).symm ▸ hs) rfl
  exact ⟨U,hU.trans hD,mU,pU,sU⟩

theorem all_tail_count_patch_partition (μ : Measure Y) [IsFiniteMeasure μ] (A : J→Set Y)
    (τ : J→Cardinal.{u}) (E : Set Y) (mE : MeasurableSet E) :
    ∃ F : ℕ→Set Y,(∀ n,MeasurableSet (F n)) ∧ (∀ n,F n⊆E) ∧
      Pairwise (Disjoint on F) ∧ μ (E\⋃ n,F n)=0 ∧ ∀ n,StableAllTailCounts μ A τ (F n) := by
  classical
  let P := {D : Set Y // D⊆E ∧ MeasurableSet D ∧ StableAllTailCounts μ A τ D}
  let e : P := ⟨∅,empty_subset _,MeasurableSet.empty,fun _=>empty_stable_count μ _⟩
  obtain ⟨J,hJ,hcov⟩ := finiteMeasure_countable_essential_cover μ (fun D : P=>D.1) (fun D=>D.2.2.1)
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
    obtain ⟨D,hD,mD,eD,sD⟩ := exists_positive_simultaneously_stable_tail_patch μ A τ (E\U) (mE.diff mU) hn
    have ee : D\U=D := sdiff_eq_left.mpr (disjoint_right.2 fun _ hu hd=>(hD hd).2 hu)
    exact eD (ee ▸ hU ⟨D,hD.trans sdiff_subset,mD,sD⟩)
  let F := disjointed (fun n=>(u n).1)
  have mm (n : ℕ) : MeasurableSet (F n) := MeasurableSet.disjointed mr _
  have sf (n : ℕ) : F n⊆(u n).1 := disjointed_subset _ _
  refine ⟨F,mm,fun n=>(sf n).trans (u n).2.1,disjoint_disjointed _,?_,?_⟩
  · rw [show (⋃ n,F n)=U from iUnion_disjointed]
    exact conull
  · exact fun n=>(u n).2.2.2.restrict (sf n) (mm n)

theorem antitone_cardinal_range_is_finite (f : Cardinal.{u}→Cardinal.{u}) (hf : Antitone f) :
    (range f).Finite := by
  have main (l : Cardinal.{u}) : ∀ κ : Cardinal.{u}, f κ=l→(f '' Ici κ).Finite := by
    refine @WellFounded.induction Cardinal.{u} (·<·) wellFounded_lt
      (fun l=>∀ κ : Cardinal.{u},f κ=l→(f '' Ici κ).Finite) l ?_
    intro l IH κ hκ
    let drop := {θ : Cardinal.{u} | κ≤θ ∧ f θ < f κ}
    by_cases h : drop.Nonempty
    · obtain ⟨θ,hθ,dmin⟩ := WellFounded.has_min wellFounded_lt drop h
      have hrec : (f '' Ici θ).Finite := IH (f θ) (hκ ▸ hθ.2) θ rfl
      refine (hrec.insert (f κ)).subset ?_
      rintro _ ⟨η,hη,rfl⟩
      by_cases hθe : θ≤η
      · exact mem_insert_of_mem _ ⟨η,hθe,rfl⟩
      · have nlt : ¬f η<f κ := fun hh=>dmin η ⟨hη,hh⟩ (lt_of_not_ge hθe)
        exact mem_insert_iff.mpr (Or.inl ((hf hη).antisymm (le_of_not_gt nlt)))
    · refine (Set.finite_singleton (f κ)).subset ?_
      rintro _ ⟨η,hη,rfl⟩
      exact (hf hη).antisymm (le_of_not_gt (fun hh=>h ⟨η,hη,hh⟩))
  have e : range f=f '' Ici (0 : Cardinal.{u}) := by
    rw [show Ici (0 : Cardinal.{u})=univ from by ext x; simp [Ici],image_univ]
  rw [e]
  exact main _ 0 rfl

#print axioms exists_positive_simultaneously_stable_tail_patch
#print axioms all_tail_count_patch_partition
#print axioms antitone_cardinal_range_is_finite
section RequestOrder
variable {K : Type u}

/-- A concrete well-founded scheduling of all source requests. Both the
unbounded ordinal case and the less-obvious finite cumulative bound are
part of its contract. -/
structure CumulativeRequestOrder (cap : K→Cardinal.{u}) where
  before : K→K→Prop
  wellFounded : WellFounded before
  comparable : ∀ i j,i≠j→before i j ∨ before j i
  cap_monotone : ∀ i j,before i j→cap i≤cap j
  fewerPredecessors : ∀ i, #({j : K | before j i})<cap i

set_option maxHeartbeats 2000000 in
theorem cumulative_request_order (τ : K→Cardinal.{u}) (C : Cardinal.{u}→Cardinal.{u})
    (anti : Antitone C) (budget : ∀ θ,#({i : K | θ≤τ i})≤C θ) :
    Nonempty (CumulativeRequestOrder (C∘τ)) := by
  classical
  let cap := C∘τ
  let low (c : Cardinal.{u}) : Set K := {j | cap j≤c}
  let grp (c : Cardinal.{u}) : Set K := {j | cap j=c}
  have all (c : Cardinal.{u}) : #(low c)≤c := by
    by_cases h : (low c).Nonempty
    · obtain ⟨v,⟨i,hi,hiv⟩,least⟩ := WellFounded.has_min wellFounded_lt (τ '' low c) (h.image τ)
      have hpart : low c⊆{j | τ i≤τ j} :=
        fun j hj=>hiv.symm ▸ le_of_not_gt (least (τ j) ⟨j,hj,rfl⟩)
      exact (Cardinal.mk_le_mk_of_subset hpart).trans ((budget (τ i)).trans hi)
    · rw [Set.not_nonempty_iff_eq_empty.mp h,Cardinal.mk_eq_zero_iff.mpr inferInstance]
      exact bot_le
  have unbound (c : Cardinal.{u}) : #((grp c) : Set K)≤#(c.ord.ToType) := by
    rw [Cardinal.mk_ord_toType]
    exact (Cardinal.mk_le_mk_of_subset (show grp c⊆low c from fun _ h=>h.le)).trans (all c)
  let e (c : Cardinal.{u}) : grp c↪c.ord.ToType :=
    Classical.choice ((Cardinal.le_def (grp c) c.ord.ToType).mp (unbound c))
  let slot (j : K) : (cap j).ord.ToType := e (cap j) ⟨j,rfl⟩
  let ix (j : K) : Ordinal.{u} := (slot j : Ordinal)
  have ix_eq (c : Cardinal.{u}) (j : K) (hj : cap j=c) :
      (e c ⟨j,hj⟩ : Ordinal)=ix j := by subst c; rfl
  let R (i j : K) := cap i<cap j ∨ (cap i=cap j ∧ ix i < ix j)
  have wf : WellFounded R := by
    let f (i : K) := (cap i,ix i)
    have w₁ : WellFounded ((·<·) : Cardinal.{u}→Cardinal.{u}→Prop) := wellFounded_lt
    have w₂ : WellFounded ((·<·) : Ordinal.{u}→Ordinal.{u}→Prop) := wellFounded_lt
    refine ((w₁.prod_lex w₂).onFun (f := f)).mono ?_
    intro i j h
    rcases h with h | ⟨he,hi⟩
    · exact Prod.Lex.left (ix i) (ix j) h
    · change Prod.Lex (·<·) (·<·) (cap i,ix i) (cap j,ix j)
      rw [he]
      exact Prod.Lex.right _ hi
  have eqix {i j : K} (he : cap i=cap j) (hh : ix i=ix j) : i=j := by
    have te : (e (cap j) ⟨i,he⟩ : Ordinal)=(e (cap j) ⟨j,rfl⟩ : Ordinal) := by
      rw [ix_eq,ix_eq,hh]
    have e' : (⟨i,he⟩ : grp (cap j))=⟨j,rfl⟩ := (e (cap j)).injective
      (Ordinal.ToType.mk.symm.injective (Subtype.ext te))
    exact congrArg Subtype.val e'
  have comp (i j : K) (ne : i≠j) : R i j ∨ R j i := by
    rcases lt_trichotomy (cap i) (cap j) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy (ix i) (ix j) with l | l | l
      · exact Or.inl (Or.inr ⟨h,l⟩)
      · exact False.elim (ne (eqix h l))
      · exact Or.inr (Or.inr ⟨h.symm,l⟩)
    · exact Or.inr (Or.inl h)
  have mono (i j : K) (h : R i j) : cap i≤cap j :=
    h.elim le_of_lt (fun e=>e.1.le)
  have finiteKeys : (range cap).Finite := (antitone_cardinal_range_is_finite C anti).subset
    (by rintro _ ⟨x,rfl⟩; exact mem_range_self (τ x))
  have pos (i : K) : 0<cap i := lt_of_lt_of_le
    (pos_iff_ne_zero.mpr fun h=>(Cardinal.mk_eq_zero_iff.mp h).false ⟨i,(show cap i≤cap i from le_rfl)⟩)
    (all (cap i))
  refine ⟨⟨R,wf,comp,mono,fun i=>?_⟩⟩
  let Pred := {j : K | R j i}
  let P := {j : K | cap j<cap i}
  let Q := {j : K | cap j=cap i ∧ ix j < ix i}
  have eq : Pred=P∪Q := rfl
  by_cases hinf : ℵ₀≤cap i
  · have hp : #P<cap i := by
      let A := range cap∩Iio (cap i)
      by_cases hA : A.Nonempty
      · obtain ⟨c,maximal⟩ := (finiteKeys.subset (inter_subset_left : A⊆range cap)).exists_maximal hA
        have hc : c<cap i := maximal.1.2
        have lead : P⊆low c := fun x hx=>le_of_not_gt fun h=>
          h.not_ge (maximal.2 (show cap x∈A from ⟨mem_range_self _,hx⟩) h.le)
        exact ((Cardinal.mk_le_mk_of_subset lead).trans (all c)).trans_lt hc
      · have he : P=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx=>hA ⟨cap x,mem_range_self _,hx⟩)
        rw [he,Cardinal.mk_eq_zero_iff.mpr inferInstance]
        exact pos i
    have hq : #Q<cap i := by
      let j₀ := slot i
      let g (j : Q) : Iio j₀ :=
        ⟨e (cap i) ⟨j.1,j.2.1⟩,Ordinal.ToType.mk.symm.lt_iff_lt.mp (by
          change (e (cap i) ⟨j.1,j.2.1⟩ : Ordinal) < ix i
          rw [ix_eq]
          exact j.2.2)⟩
      have inj : Injective g := by
        intro v w h
        have E : e (cap i) ⟨v.1,v.2.1⟩=e (cap i) ⟨w.1,w.2.1⟩ := Subtype.ext_iff.mp h
        exact Subtype.ext (congrArg (fun j : grp (cap i)=>j.1) ((e (cap i)).injective E))
      have m : #(Iio j₀)<cap i := by
        simpa only [j₀,Cardinal.mk_ord_toType] using
          (Cardinal.mk_Iio_lt j₀ (by simp))
      exact (Cardinal.mk_le_of_injective inj).trans_lt m
    exact ((congrArg (fun B : Set K=>#B) eq).le.trans (Cardinal.mk_union_le P Q)).trans_lt
      (Cardinal.add_lt_of_lt hinf hp hq)
  · have ins : insert i Pred⊆low (cap i) := by
      intro j hj
      rcases mem_insert_iff.mp hj with e | h
      · subst j; change cap i≤cap i; exact le_rfl
      · exact mono _ _ h
    have ni : i∉Pred := fun h=>h.elim (fun hi=>lt_irrefl _ hi) (fun hi=>lt_irrefl _ hi.2)
    have sum : #Pred+1≤cap i :=
      (Cardinal.mk_insert ni) ▸ ((Cardinal.mk_le_mk_of_subset ins).trans (all _))
    have finite : #Pred<ℵ₀ := lt_of_le_of_lt
      ((Cardinal.mk_le_mk_of_subset (subset_insert i Pred)).trans ((Cardinal.mk_le_mk_of_subset ins).trans (all _)))
      (lt_of_not_ge hinf)
    exact (Order.lt_succ (#Pred)).trans_le ((Cardinal.succ_eq_of_lt_aleph0 finite).symm ▸ sum)

#print axioms cumulative_request_order
end RequestOrder

section PhysicalRequestPlacement
variable {K : Type u}

theorem finite_partial_slot_histories_constant (μ : Measure Y) (A : J→Set Y)
    (dom : K→Set Y) (mDom : ∀ k,MeasurableSet (dom k))
    (old : ∀ k,SlotRow μ A (dom k)) (L : Finset K)
    {E : Set Y} (mE : MeasurableSet E) (pE : μ E≠0) :
    ∃ (P : Set Y) (U : Finset J),P⊆E ∧ MeasurableSet P ∧ μ P≠0 ∧ U.card≤L.card ∧
      ∀ k∈L,Disjoint P (dom k) ∨ ∃ j∈U,P⊆(old k).cell j := by
  classical
  induction L using Finset.induction_on generalizing E with
  | empty => exact ⟨E,∅,subset_rfl,mE,pE,by simp,by simp⟩
  | insert k L hk ih =>
    by_cases h : μ (E∩dom k)=0
    · let Q := E\dom k
      have hQ : μ Q≠0 := by
        intro h0
        apply pE
        have ee : E=(E∩dom k)∪Q := by ext x; simp [Q]
        exact ee.symm ▸ measure_union_null h h0
      obtain ⟨P,U,hPQ,mP,eP,len,oldfixed⟩ := ih (mE.diff (mDom k)) hQ
      refine ⟨P,U,hPQ.trans sdiff_subset,mP,eP,by
        rw [Finset.card_insert_of_notMem hk]; exact len.trans (Nat.le_succ _),?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Or.inl (disjoint_left.mpr fun _ hx hy=>(hPQ hx).2 hy)
      · exact oldfixed i hi
    · obtain ⟨j,hj⟩ := (old k).exists_positive_cell (F:=E∩dom k) inter_subset_right h
      let Q := (E∩dom k)∩(old k).cell j
      obtain ⟨P,U,hPQ,mP,eP,len,oldfixed⟩ := ih ((mE.inter (mDom k)).inter ((old k).meas j)) hj
      refine ⟨P,insert j U,hPQ.trans (inter_subset_left.trans inter_subset_left),mP,eP,by
        rw [Finset.card_insert_of_notMem hk]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ len),?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Or.inr ⟨j,Finset.mem_insert_self _ _,hPQ.trans inter_subset_right⟩
      · rcases oldfixed i hi with d | ⟨q,hq,hP⟩
        · exact Or.inl d
        · exact Or.inr ⟨q,Finset.mem_insert_of_mem hq,hP⟩

theorem extend_partial_typed_slot_history (μ : Measure Y) [IsFiniteMeasure μ]
    (A : J→Set Y) (mA : ∀ i,MeasurableSet (A i)) (τ : J→Cardinal.{u})
    (κ : Cardinal.{u}) {E V : Set Y} (mV : MeasurableSet V) (hVE : V⊆E)
    (stable : StableCount μ (fun j : CumulativeSlot τ κ=>A j.1) E)
    (dom : K→Set Y) (mDom : ∀ k,MeasurableSet (dom k)) (old : ∀ k,SlotRow μ A (dom k))
    (cap : #K<cumulativeCount μ A τ E κ) :
    ∃ r : SlotRow μ A V,(∀ j,(r.cell j).Nonempty→κ≤τ j) ∧
      ∀ k j,Disjoint (r.cell j) ((old k).cell j) := by
  classical
  let capN := cumulativeCount μ A τ E κ
  have finish (B : J→Set Y) (mB : ∀ i,MeasurableSet (B i))
      (cov : ∀ D⊆V,MeasurableSet D→μ D≠0→∃ i,μ (D∩B i)≠0)
      (sub : ∀ i,B i⊆A i) (elig : ∀ i,(B i).Nonempty→κ≤τ i)
      (sep : ∀ k j,Disjoint (B j) ((old k).cell j)) :
      ∃ r : SlotRow μ A V,(∀ j,(r.cell j).Nonempty→κ≤τ j) ∧
        ∀ k j,Disjoint (r.cell j) ((old k).cell j) := by
    obtain ⟨r⟩ := slotRow_exists μ B mB mV cov
    exact ⟨⟨r.cell,r.meas,fun i=>(r.inside i).trans (inter_subset_inter_right _ (sub i)),
      r.separate,r.support_countable,r.full⟩,
      fun j h=>elig j (h.mono ((r.inside j).trans inter_subset_right)),
      fun k j=>(sep k j).mono_left ((r.inside j).trans inter_subset_right)⟩
  have eligible_slot {D : Set Y} (hD : D⊆V) (mD : MeasurableSet D) (pD : μ D≠0)
      (U : Set J) (lim : #U<capN) :
      ∃ j,κ≤τ j ∧ μ (D∩A j)≠0 ∧ j∉U := by
    by_contra! bad
    let H := positiveSlots μ (fun j : CumulativeSlot τ κ=>A j.1) D
    let f (i : H) : U := ⟨i.1.1,bad i.1.1 i.1.2 i.2⟩
    have le : #H≤#U := Cardinal.mk_le_of_injective (f := f)
      (fun _ _ h=>Subtype.ext (Subtype.ext (congrArg (fun z : U=>z.1) h)))
    have e : #H=capN := stable D (hD.trans hVE) mD pD
    exact lim.not_ge (e ▸ le)
  by_cases big : ℵ₀<capN
  · let U := ⋃ k,(old k).used
    have uSmall : #U<capN := by
      rcases isEmpty_or_nonempty K with h | h
      · have he : U=∅ := Set.iUnion_of_empty _
        rw [he,Cardinal.mk_eq_zero_iff.mpr inferInstance]
        exact Cardinal.aleph0_pos.trans big
      · exact ((Cardinal.mk_iUnion_le (fun k=>(old k).used)).trans (mul_le_mul' le_rfl
          (ciSup_le (fun k=>Cardinal.le_aleph0_iff_set_countable.mpr (old k).support_countable)))).trans_lt
          (Cardinal.mul_lt_of_lt big.le cap big)
    let B (i : J) := if κ≤τ i ∧ i∉U then A i else ∅
    apply finish B (fun i=>by by_cases h : κ≤τ i ∧ i∉U <;> simp [B,h,mA i]) ?_ ?_ ?_ ?_
    · intro D hD mD pD
      obtain ⟨j,hj,pj,nj⟩ := eligible_slot hD mD pD U uSmall
      have h : κ≤τ j ∧ j∉U := ⟨hj,nj⟩
      exact ⟨j,by simpa only [B,ite_eq_left h] using pj⟩
    · intro j; by_cases h : κ≤τ j ∧ j∉U <;> simp [B,h]
    · intro j h
      by_contra hn
      have hf : ¬(κ≤τ j ∧ j∉U) := fun hh=>hn hh.1
      simp only [B,ite_eq_right hf,Set.not_nonempty_empty] at h
    · intro k j
      apply disjoint_left.mpr
      intro x hx hy
      have hu : j∈U := mem_iUnion.mpr ⟨k,x,hy⟩
      have hf : ¬(κ≤τ j ∧ j∉U) := fun h=>h.2 hu
      simp only [B,ite_eq_right hf,mem_empty_iff_false] at hx
  · have finite : Finite K := Cardinal.mk_lt_aleph0_iff.mp (cap.trans_le (le_of_not_gt big))
    let _ := finite
    let _ : Fintype K := Fintype.ofFinite _
    let B (i : J) := if κ≤τ i then A i\⋃ k,(old k).cell i else ∅
    apply finish B ?_ ?_ ?_ ?_ ?_
    · intro i
      by_cases h : κ≤τ i
      · simp only [B,ite_eq_left h]
        exact (mA i).diff (MeasurableSet.iUnion (fun k=>(old k).meas i))
      · simp only [B,ite_eq_right h]; exact MeasurableSet.empty
    · intro D hD mD pD
      obtain ⟨P,U,hPD,mP,pP,len,hist⟩ := finite_partial_slot_histories_constant μ A dom mDom old
        (Finset.univ : Finset K) mD pD
      have uSmall : #(U : Set J)<capN := by
        have e : #(U : Set J)=(U.card:Cardinal.{u}) := Cardinal.mk_coe_finset
        rw [e]
        apply lt_of_le_of_lt ?_ cap
        rw [Cardinal.mk_fintype]
        exact_mod_cast (len.trans_eq Finset.card_univ)
      obtain ⟨j,hj,pj,nj⟩ := eligible_slot (hPD.trans hD) mP pP (U : Set J) uSmall
      refine ⟨j,fun h=>pj (measure_mono_null ?_ h)⟩
      intro x hx
      refine ⟨hPD hx.1,?_⟩
      simp only [B,ite_eq_left hj]
      refine ⟨hx.2,?_⟩
      intro hu
      obtain ⟨k,hk⟩ := mem_iUnion.mp hu
      rcases hist k (Finset.mem_univ _) with d | ⟨i,hi,hp⟩
      · exact disjoint_left.mp d hx.1 ((old k).inside _ hk).1
      · exact disjoint_left.mp ((old k).separate (fun e : i=j=>nj (e ▸ (show i∈(U : Set J) from hi)))) (hp hx.1) hk
    · intro i
      by_cases h : κ≤τ i
      · simp only [B,ite_eq_left h]; exact sdiff_subset
      · simp only [B,ite_eq_right h]; exact empty_subset _
    · intro i h
      by_contra hn
      simp only [B,ite_eq_right hn,Set.not_nonempty_empty] at h
    · intro k i
      by_cases h : κ≤τ i
      · simp only [B,ite_eq_left h]
        exact disjoint_left.mpr fun x hx hy=>hx.2 (mem_iUnion.mpr ⟨k,hy⟩)
      · simp only [B,ite_eq_right h]; exact empty_disjoint _

/-- Actual full partial track for every active request, with its own
literal domain and no shared physical target slot at a base point. -/
theorem allocate_all_eligible_slots (μ : Measure Y) [IsFiniteMeasure μ]
    (A : J→Set Y) (mA : ∀ j,MeasurableSet (A j)) (τ : J→Cardinal.{u})
    (D : K→Set Y) (mD : ∀ k,MeasurableSet (D k)) (σ : K→Cardinal.{u})
    (E : Set Y) (hD : ∀ k,D k⊆E) (stable : StableAllTailCounts μ A τ E)
    (h : ∀ κ,#({i : K | κ≤σ i})≤cumulativeCount μ A τ E κ) :
    ∃ r : ∀ k,SlotRow μ A (D k),
      (∀ k j,((r k).cell j).Nonempty→σ k≤τ j) ∧
      Pairwise (fun i j=>∀ t,Disjoint ((r i).cell t) ((r j).cell t)) := by
  classical
  obtain ⟨ord⟩ := cumulative_request_order σ (cumulativeCount μ A τ E)
    (cumulativeCount_antitone μ A τ E) h
  let step (k : K) (prev : ∀ j,ord.before j k→SlotRow μ A (D j)) :
      {r : SlotRow μ A (D k) // (∀ j,(r.cell j).Nonempty→σ k≤τ j) ∧
        ∀ i (hi : ord.before i k) j,Disjoint (r.cell j) ((prev i hi).cell j)} := by
    let oldDom (i : {i // ord.before i k}) := D i.1
    let old (i : {i // ord.before i k}) := prev i.1 i.2
    have hh := extend_partial_typed_slot_history μ A mA τ (σ k) (mD k) (hD k)
      (stable (σ k)) oldDom (fun i=>mD i.1) old (ord.fewerPredecessors k)
    exact ⟨Classical.choose hh,(Classical.choose_spec hh).1,fun i hi j=>(Classical.choose_spec hh).2 ⟨i,hi⟩ j⟩
  let r : ∀ k,SlotRow μ A (D k) := ord.wellFounded.fix fun k prev=>(step k prev).1
  have e (k : K) : r k=(step k (fun j _=>r j)).1 := ord.wellFounded.fix_eq _ _
  refine ⟨r,fun i j=>e i ▸ (step i (fun j _=>r j)).2.1 j,?_⟩
  intro i j h t
  rcases ord.comparable i j h with h | h
  · rw [e j]
    exact ((step j (fun j _=>r j)).2.2 i h t).symm
  · rw [e i]
    exact (step i (fun j _=>r j)).2.2 j h t

#print axioms extend_partial_typed_slot_history
#print axioms allocate_all_eligible_slots
end PhysicalRequestPlacement

end
end InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
