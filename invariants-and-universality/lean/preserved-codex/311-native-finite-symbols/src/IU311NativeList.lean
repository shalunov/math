import IU311Omit

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment
open IU311FiniteSymbols IU311OrderedWindows IU311OrdinalReadout IU311Omit
open scoped Classical IU311FiniteSymbols Topology

namespace IU311NativeList

theorem eqOpt_borel {Z : Type*} [MeasurableSpace Z] {f g : Z → Option Cantor}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {z | f z = g z} := by
  have e : {z | f z = g z} = {z | encodeOptional (f z) = encodeOptional (g z)} := by
    ext z
    exact ⟨congrArg encodeOptional,fun h => encodeOptional_injective h⟩
  rw [e]
  exact measurableSet_eq_fun (encodeOptional_measurable.comp hf) (encodeOptional_measurable.comp hg)

def Enough (q : Padded) : Prop :=
  ∀ m : ℕ, ∃ f : Fin m → ℕ, Injective (q ∘ f) ∧ ∀ i, q (f i) ≠ none

theorem enough_iff_infinite (q : Padded) : Enough q ↔ (denote q).Infinite := by
  constructor
  · intro en
    by_contra hi
    let card : Fintype (denote q) := (finite_def.mp (not_infinite.mp hi)).some
    let m := Fintype.card (denote q)
    obtain ⟨f,fi,hn⟩ := en (m+1)
    have se (i : Fin (m+1)) : ∃ v, q (f i) = some v := by
      cases h : q (f i) with
      | none => exact (hn i h).elim
      | some v => exact ⟨v,rfl⟩
    choose v hv using se
    let f' (i : Fin (m+1)) : denote q := ⟨v i,f i,hv i⟩
    have inj : Injective f' := by
      intro a b h
      have h' : v a = v b := congrArg Subtype.val h
      apply fi
      change q (f a) = q (f b)
      rw [hv a,hv b,h']
    have h := Fintype.card_le_of_injective f' inj
    rw [Fintype.card_fin] at h
    change m+1 ≤ m at h
    omega
  · intro inf m
    let a := Set.Infinite.natEmbedding (denote q) inf
    have ex (i : Fin m) : ∃ k, q k = some (a i.val).val := (a i.val).property
    choose f hf using ex
    refine ⟨f,?_,fun i => by rw [hf i]; exact Option.some_ne_none _⟩
    intro i j h
    change q (f i) = q (f j) at h
    rw [hf i,hf j] at h
    exact Fin.ext (a.injective (Subtype.ext (Option.some.inj h)))

theorem infinite_borel {Z : Type*} [MeasurableSpace Z] {L : Z → Padded}
    (hL : Measurable L) : MeasurableSet {z | (denote (L z)).Infinite} := by
  simp only [← enough_iff_infinite,Enough,Function.Injective,Function.comp_apply,ofPred_forall,ofPred_exists]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun f => ?_
  have e : {z | (∀ ⦃i j : Fin m⦄, L z (f i) = L z (f j) → i=j) ∧
      ∀ i : Fin m, L z (f i) ≠ none} =
      (⋂ i : Fin m, ⋂ j : Fin m, {z | L z (f i) = L z (f j) → i=j}) ∩
      (⋂ i : Fin m, {z | L z (f i) = none}ᶜ) := by
    ext z
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_compl_iff]
  rw [e]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    (eqOpt_borel (hL.eval (a := f i)) (hL.eval (a := f j))).imp
      (MeasurableSet.const (i=j))).inter
    (MeasurableSet.iInter fun i => (eqOpt_borel (hL.eval (a := f i)) measurable_const).compl)

def CodeSubset (q r : Padded) : Prop :=
  ∀ i, q i = none ∨ ∃ j, q i = r j

theorem codeSubset_iff {q r : Padded} : CodeSubset q r ↔ denote q ⊆ denote r := by
  constructor
  · rintro h _ ⟨i,hi⟩
    rcases h i with hn | ⟨j,hj⟩
    · rw [hi] at hn
      cases hn
    · exact ⟨j,hj.symm.trans hi⟩
  · intro h i
    cases he : q i with
    | none => exact Or.inl rfl
    | some x =>
      obtain ⟨j,hj⟩ := h ⟨i,he⟩
      exact Or.inr ⟨j,hj.symm⟩

theorem codeSubset_borel {Z : Type*} [MeasurableSpace Z] {L R : Z → Padded}
    (hL : Measurable L) (hR : Measurable R) : MeasurableSet {z | CodeSubset (L z) (R z)} := by
  simp only [CodeSubset,ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have e : {z | L z i = none ∨ ∃ j, L z i = R z j} =
      {z | L z i = none} ∪ ⋃ j, {z | L z i = R z j} := by ext z; simp
  rw [e]
  exact (eqOpt_borel (hL.eval (a := i)) measurable_const).union
    (MeasurableSet.iUnion fun j => eqOpt_borel (hL.eval (a := i)) (hR.eval (a := j)))

theorem denoteEq_borel {Z : Type*} [MeasurableSpace Z] {L R : Z → Padded}
    (hL : Measurable L) (hR : Measurable R) : MeasurableSet {z | denote (L z) = denote (R z)} := by
  have e : {z | denote (L z) = denote (R z)} =
      {z | CodeSubset (L z) (R z)} ∩ {z | CodeSubset (R z) (L z)} := by
    ext z
    exact ⟨fun e => ⟨codeSubset_iff.mpr e.le,codeSubset_iff.mpr e.ge⟩,
      fun h => (codeSubset_iff.mp h.1).antisymm (codeSubset_iff.mp h.2)⟩
  rw [e]
  exact (codeSubset_borel hL hR).inter (codeSubset_borel hR hL)

def Valid {n : ℕ} (q : PaddedTuple n) : Prop :=
  (∀ i, (denote (q i)).Infinite) ∧ Injective (fun i => denote (q i))

theorem valid_iff {n : ℕ} (q : PaddedTuple n) : Valid q ↔ ∃ t, Presents q t := by
  constructor
  · intro h
    refine ⟨⟨fun i => ⟨denote (q i),denote_countable (q i),h.1 i⟩,?_⟩,fun _ => rfl⟩
    exact fun _ _ e => h.2 (congrArg Subtype.val e)
  · rintro ⟨t,h⟩
    refine ⟨fun i => (h i).symm ▸ (t i).property.2,?_⟩
    intro i j e
    exact t.injective (Subtype.ext ((h i).symm.trans (e.trans (h j))))

theorem valid_borel {n : ℕ} : MeasurableSet {q : PaddedTuple n | Valid q} := by
  have e : {q : PaddedTuple n | Valid q} =
      (⋂ i : Fin n, {q | (denote (q i)).Infinite}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, {q | denote (q i) = denote (q j) → i=j}) := by
    ext q
    simp only [Valid,Function.Injective,mem_ofPred_eq,mem_inter_iff,mem_iInter]
  rw [e]
  exact (MeasurableSet.iInter fun i => infinite_borel (measurable_pi_apply i)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      (denoteEq_borel (measurable_pi_apply i) (measurable_pi_apply j)).imp
        (MeasurableSet.const (i=j)))

/-- Compute the real list on valid inputs, and use a literal constantly blank
output on all other enumerations. No regularity of the user's original
lift on malformed presentations is assumed. -/
noncomputable def safeLift {n : ℕ} (H : ListObservation n) (q : PaddedTuple n) : Padded :=
  if Valid q then H.lift q else fun _ => none

theorem safeLift_borel {n : ℕ} (H : ListObservation n) : Measurable (safeLift H) :=
  Measurable.ite valid_borel H.borel measurable_const

theorem safeLift_value {n : ℕ} (H : ListObservation n) {q : PaddedTuple n} {t : Tuple n}
    (ht : Presents q t) : denote (safeLift H q) = (H.value t).val := by
  rw [safeLift,ite_eq_left ((valid_iff q).mpr ⟨t,ht⟩)]
  exact H.computes ht

theorem safeLift_invariant {n : ℕ} (H : ListObservation n) {q q' : PaddedTuple n}
    (eq : ∀ i, denote (q i) = denote (q' i)) :
    denote (safeLift H q) = denote (safeLift H q') := by
  by_cases h : Valid q
  · obtain ⟨t,ht⟩ := (valid_iff q).mp h
    exact (safeLift_value H ht).trans (safeLift_value H (fun i => (eq i).symm.trans (ht i))).symm
  · have h' : ¬ Valid q' := by
      intro x
      obtain ⟨t,ht⟩ := (valid_iff q').mp x
      exact h ((valid_iff q).mpr ⟨t,fun i => (eq i).trans (ht i)⟩)
    simp only [safeLift,ite_eq_right h,ite_eq_right h']

noncomputable def rowListLift {ι : Type*} {n : ℕ} (e : ℕ ≃ ι × ℕ) (A : ι → Set (Fin n))
    (H : ListObservation n) : IU311OrderedWindows.Array ι → Padded :=
  safeLift H ∘ packed e A

theorem rowListLift_borel {ι : Type*} {n : ℕ} (e : ℕ ≃ ι × ℕ) (A : ι → Set (Fin n))
    (H : ListObservation n) : Measurable (rowListLift e A H) :=
  (safeLift_borel H).comp (packed_measurable e A)

theorem rowList_invariant {ι : Type*} {n : ℕ} (e : ℕ ≃ ι × ℕ) (A : ι → Set (Fin n))
    (H : ListObservation n) {x y : IU311OrderedWindows.Array ι}
    (h : ∀ a, rowRange x a = rowRange y a) :
    denote (rowListLift e A H x) = denote (rowListLift e A H y) := by
  apply safeLift_invariant
  intro i
  rw [denote_packed,denote_packed]
  simp only [h]

end IU311NativeList

#print axioms IU311NativeList.valid_borel
#print axioms IU311NativeList.safeLift_value
#print axioms IU311NativeList.rowListLift_borel
#print axioms IU311NativeList.rowList_invariant

namespace IU311NativeList

def canonicalBank (q : Padded) : ℕ → Cantor
  | 0 => fun _ => false
  | k+1 => encodeOptional (q k)

theorem canonicalBank_measurable {Z : Type*} [MeasurableSpace Z] {L : Z → Padded}
    (hL : Measurable L) (k : ℕ) : Measurable (fun z => canonicalBank (L z) k) := by
  cases k
  · exact measurable_const
  · exact encodeOptional_measurable.comp (hL.eval)

theorem canonicalBank_range (q : Padded) :
    range (canonicalBank q) = insert (fun _ => false) (tagged '' denote q) := by
  ext y
  constructor
  · rintro ⟨k,rfl⟩
    cases k with
    | zero => exact mem_insert _ _
    | succ k =>
      cases hq : q k with
      | none =>
        exact mem_insert_iff.mpr (Or.inl (by simp [canonicalBank,hq,encodeOptional]))
      | some x =>
        exact mem_insert_of_mem _ ⟨x,⟨k,hq⟩,by simp [canonicalBank,hq,encodeOptional]⟩
  · rintro (rfl | ⟨x,⟨k,hk⟩,rfl⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨k+1,by simp [canonicalBank,hk,encodeOptional]⟩

theorem infinite_partition {ι : Type*} (e : ℕ ≃ ι × ℕ) (k : ℕ) :
    {j | (e j).1 = (e k).1}.Infinite := by
  apply Set.Infinite.mono _ (infinite_range_of_injective (f := fun n : ℕ => e.symm ((e k).1,n)) ?_)
  · rintro _ ⟨n,rfl⟩
    simp
  · intro a b h
    exact (Prod.mk.inj (e.symm.injective h)).2

theorem flat_part_rowRange {ι : Type*} (e : ℕ ≃ ι × ℕ) (z : ValueList) (σ : ℕ ≃ ℕ)
    (same : ∀ i, (e (σ i)).1 = (e i).1) (a : ι) :
    rowRange (flattenHomeo e (z ∘ σ)) a = rowRange (flattenHomeo e z) a := by
  ext y
  constructor
  · rintro ⟨k,h⟩
    let b := σ (e.symm (a,k))
    have htag : (e b).1 = a := (same (e.symm (a,k))).trans (by simp)
    have eq : (a,(e b).2) = e b := Prod.ext htag.symm rfl
    refine ⟨(e b).2,?_⟩
    change z (e.symm (a,(e b).2)) = y
    rw [eq,e.symm_apply_apply]
    exact h
  · rintro ⟨k,h⟩
    let b := σ.symm (e.symm (a,k))
    have hb : σ b = e.symm (a,k) := σ.apply_symm_apply _
    have hh : (e b).1 = a := (same b).symm.trans (by rw [hb,e.apply_symm_apply])
    have eq : (a,(e b).2) = e b := Prod.ext hh.symm rfl
    refine ⟨(e b).2,?_⟩
    change z (σ (e.symm (a,(e b).2))) = y
    rw [eq,e.symm_apply_apply,hb]
    exact h

theorem flatList_category_donor_input {ι : Type} {n : ℕ} (e : ℕ ≃ ι × ℕ)
    (A : ι → Set (Fin n)) (H : ListObservation n) :
    ∃ L : ValueList → Set Cantor, ∃ k : ℕ → ValueList → Cantor,
      (∀ z, (L z).Countable) ∧ (∀ i, Measurable (k i)) ∧
      (∀ z, range (fun i => k i z) = insert (fun _ => false) (tagged '' L z)) ∧
      (∀ (σ : ℕ ≃ ℕ) (z : ValueList), (∀ i, (e (σ i)).1 = (e i).1) → L (z ∘ σ) = L z) ∧
      (∀ z t, Presents (packed e A (flattenHomeo e z)) t → L z = (H.value t).val) := by
  let cPair : Countable (ι × ℕ) := Countable.of_equiv ℕ e
  let cTag : Countable ι := Function.Injective.countable (f := fun a : ι => (a,(0 : ℕ)))
    (fun _ _ h => (Prod.mk.inj h).1)
  let q : ValueList → Padded := rowListLift e A H ∘ flattenHomeo e
  have mq : Measurable q := (rowListLift_borel e A H).comp (flattenHomeo e).continuous.measurable
  refine ⟨fun z => denote (q z),fun i z => canonicalBank (q z) i,
    fun z => denote_countable _,canonicalBank_measurable mq,fun z => canonicalBank_range (q z),?_,?_⟩
  · intro σ z h
    exact rowList_invariant e A H (flat_part_rowRange e z σ h)
  · intro z t h
    exact safeLift_value H h

end IU311NativeList

#print axioms IU311NativeList.canonicalBank_range
#print axioms IU311NativeList.infinite_partition
#print axioms IU311NativeList.flat_part_rowRange
#print axioms IU311NativeList.flatList_category_donor_input
