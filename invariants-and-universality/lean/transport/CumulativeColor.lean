module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

open Set MeasureTheory Function

namespace InvariantsUniversality.HKLSuccessor

/-- A Borel coloring of the graph induced on a particular raw domain. -/
structure Coloring {X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    (R : Set (X × X)) (A : Set X) where
  value : A → C
  measurable_value : Measurable value
  proper : ∀ x y : A, (x.val,y.val) ∈ R → value x ≠ value y

def liveAfter {X : Type*} (Y : Set X) (B : ℕ → Set X) : Set X :=
  Y \ ⋃ n, B n

theorem liveAfter_subset {X : Type*} (Y : Set X) (B : ℕ → Set X) :
    liveAfter Y B ⊆ Y := Set.sdiff_subset

def includeRemoved {X : Type*} {Y : Set X} {B : ℕ → Set X} (x : ↥(Yᶜ)) :
    ↥((liveAfter Y B)ᶜ) := ⟨x.val,fun hx => x.property hx.1⟩

/-- The exact old and fresh color equations. The choice is the least index of
a cut containing the newly removed point, not an arbitrary new color. -/
structure Cumulative {X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    {R : Set (X × X)} {Y : Set X} (B : ℕ → Set X) (old : Coloring (C := C) R Yᶜ) where
  next : Coloring (C := C ⊕ ℕ) R (liveAfter Y B)ᶜ
  oldExact : ∀ x : ↥(Yᶜ), next.value (includeRemoved (B := B) x) = Sum.inl (old.value x)
  freshExact : ∀ x : ↥((liveAfter Y B)ᶜ), x.val ∈ Y →
    ∃ n, x.val ∈ B n ∧ (∀ m < n, x.val ∉ B m) ∧ next.value x = Sum.inr n

/-- Miller Lemma 7 with an arbitrary old palette. The new palette is its
disjoint sum with the new natural-number indices. -/
theorem exists_cumulative_coloring {X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    {R : Set (X × X)} {Y : Set X} (hY : MeasurableSet Y)
    (B : ℕ → Set X) (hB : ∀ n, MeasurableSet (B n))
    (hInd : ∀ n x, x ∈ B n → ∀ y ∈ B n, (x,y) ∉ R)
    (old : Coloring (C := C) R Yᶜ) :
    Nonempty (Cumulative B old) := by
  classical
  let U := ⋃ n, B n
  have hex (x : U) : ∃ n, x.val ∈ B n := mem_iUnion.mp x.property
  let hit (x : U) : ℕ := Nat.find (hex x)
  have hhit : Measurable hit :=
    measurable_find hex (fun n => (hB n).preimage measurable_subtype_coe)
  let oldPart : Set ↥((liveAfter Y B)ᶜ) := {x | x.val ∈ Yᶜ}
  have hOldB : MeasurableSet oldPart := hY.compl.preimage measurable_subtype_coe
  let asOld (x : oldPart) : ↥(Yᶜ) := ⟨x.val.val,x.property⟩
  have asOldM : Measurable asOld := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  have inY (x : ↥(oldPartᶜ)) : x.val.val ∈ Y := by
    have hn : ¬ x.val.val ∉ Y := x.property
    exact Classical.byContradiction hn
  let asNew (x : ↥(oldPartᶜ)) : U :=
    ⟨x.val.val,by
      by_contra h
      exact x.val.property ⟨inY x,h⟩⟩
  have asNewM : Measurable asNew := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  let c (x : ↥((liveAfter Y B)ᶜ)) : C ⊕ ℕ :=
    if h : x ∈ oldPart then Sum.inl (old.value (asOld ⟨x,h⟩))
    else Sum.inr (hit (asNew ⟨x,h⟩))
  have hc : Measurable c :=
    (measurable_inl.comp (old.measurable_value.comp asOldM)).dite
      (measurable_inr.comp (hhit.comp asNewM)) hOldB
  have cOld (x : ↥((liveAfter Y B)ᶜ)) (h : x.val ∈ Yᶜ) :
      c x = Sum.inl (old.value ⟨x.val,h⟩) := by
    have hx : x ∈ oldPart := h
    simp only [c,hx,dite_true,asOld]
  have cNew (x : ↥((liveAfter Y B)ᶜ)) (hy : x.val ∈ Y) :
      ∃ n, x.val ∈ B n ∧ (∀ m < n, x.val ∉ B m) ∧ c x = Sum.inr n := by
    have h : x ∉ oldPart := fun hx => hx hy
    let z := asNew ⟨x,h⟩
    refine ⟨hit z, Nat.find_spec (hex z),fun m hm => Nat.find_min (hex z) hm,?_⟩
    simp only [c,h,dite_false,z]
  refine ⟨⟨⟨c,hc,?_⟩,fun x => cOld (includeRemoved (B := B) x) x.property,cNew⟩⟩
  intro x y hxy hsame
  by_cases hx : x.val ∈ Y
  · obtain ⟨n,hn,_,hcx⟩ := cNew x hx
    by_cases hy : y.val ∈ Y
    · obtain ⟨m,hm,_,hcy⟩ := cNew y hy
      have he : n = m := Sum.inr.inj (hcx.symm.trans (hsame.trans hcy))
      exact hInd n x.val hn y.val (he.symm ▸ hm) hxy
    · have he : (Sum.inr n : C ⊕ ℕ) = Sum.inl (old.value ⟨y.val,hy⟩) :=
        hcx.symm.trans (hsame.trans (cOld y hy))
      cases he
  · by_cases hy : y.val ∈ Y
    · obtain ⟨m,_,_,hcy⟩ := cNew y hy
      have he : (Sum.inl (old.value ⟨x.val,hx⟩) : C ⊕ ℕ) = Sum.inr m :=
        (cOld x hx).symm.trans (hsame.trans hcy)
      cases he
    · exact old.proper ⟨x.val,hx⟩ ⟨y.val,hy⟩ hxy
        (Sum.inl.inj ((cOld x hx).symm.trans (hsame.trans (cOld y hy))))

/-- Fixed-palette form. The two tag maps need be disjoint only on old colors
actually realized. This allows the old tag map to be the literal identity. -/
theorem Cumulative.relabel {X C K : Type*} [MeasurableSpace X] [MeasurableSpace C]
    [MeasurableSpace K] {R : Set (X × X)} {Y : Set X} {B : ℕ → Set X}
    {old : Coloring (C := C) R Yᶜ} (step : Cumulative B old)
    {j : C → K} {fresh : ℕ → K} (hj : Measurable j) (hf : Measurable fresh)
    (hji : Set.InjOn j (Set.range old.value)) (hfi : Injective fresh)
    (hsep : ∀ x : ↥(Yᶜ), ∀ n, j (old.value x) ≠ fresh n) :
    ∃ d : Coloring (C := K) R (liveAfter Y B)ᶜ,
      (∀ x : ↥(Yᶜ), d.value (includeRemoved (B := B) x) = j (old.value x)) ∧
      (∀ x : ↥((liveAfter Y B)ᶜ), x.val ∈ Y →
        ∃ n, x.val ∈ B n ∧ (∀ m < n, x.val ∉ B m) ∧ d.value x = fresh n) := by
  classical
  let map : C ⊕ ℕ → K := Sum.elim j fresh
  let d (x : ↥((liveAfter Y B)ᶜ)) := map (step.next.value x)
  have hmap : Measurable map := hj.sumElim hf
  have hValueOld (x : ↥((liveAfter Y B)ᶜ)) (hx : x.val ∉ Y) :
      step.next.value x = Sum.inl (old.value ⟨x.val,hx⟩) :=
    step.oldExact ⟨x.val,hx⟩
  have dOld (x : ↥((liveAfter Y B)ᶜ)) (hx : x.val ∉ Y) :
      d x = j (old.value ⟨x.val,hx⟩) := congrArg map (hValueOld x hx)
  have dNew (x : ↥((liveAfter Y B)ᶜ)) (hx : x.val ∈ Y) :
      ∃ n, x.val ∈ B n ∧ (∀ m < n, x.val ∉ B m) ∧
        step.next.value x = Sum.inr n ∧ d x = fresh n := by
    obtain ⟨n,hn,hmin,hval⟩ := step.freshExact x hx
    exact ⟨n,hn,hmin,hval,congrArg map hval⟩
  refine ⟨⟨d,hmap.comp step.next.measurable_value,?_⟩,fun x => dOld (includeRemoved (B := B) x) x.property,?_⟩
  · intro x y hxy he
    apply step.next.proper x y hxy
    by_cases hx : x.val ∈ Y <;> by_cases hy : y.val ∈ Y
    · obtain ⟨n,_,_,hcx,hdx⟩ := dNew x hx
      obtain ⟨m,_,_,hcy,hdy⟩ := dNew y hy
      exact hcx.trans ((congrArg Sum.inr (hfi (hdx.symm.trans (he.trans hdy)))).trans hcy.symm)
    · obtain ⟨n,_,_,_,hdx⟩ := dNew x hx
      exact (hsep ⟨y.val,hy⟩ n ((dOld y hy).symm.trans (he.symm.trans hdx))).elim
    · obtain ⟨m,_,_,_,hdy⟩ := dNew y hy
      exact (hsep ⟨x.val,hx⟩ m ((dOld x hx).symm.trans (he.trans hdy))).elim
    · have hxy' := hji (Set.mem_range_self ⟨x.val,hx⟩) (Set.mem_range_self ⟨y.val,hy⟩)
        ((dOld x hx).symm.trans (he.trans (dOld y hy)))
      exact (hValueOld x hx).trans ((congrArg Sum.inl hxy').trans (hValueOld y hy).symm)
  · intro x hx
    obtain ⟨n,hn,hmin,_,hd⟩ := dNew x hx
    exact ⟨n,hn,hmin,hd⟩

end InvariantsUniversality.HKLSuccessor

end

