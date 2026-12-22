module

public import LNGraphs

@[expose] public section

open Set Function MeasureTheory

namespace InvariantsUniversality.AnchorLookup

abbrev Compatible {Y P : Type*} (S : Set (Y × P)) := S
abbrev Fiber {Y P : Type*} (S : Set (Y × P)) (y : Y) := {p : P // (y,p) ∈ S}

def anchoredCompare {Y P : Type*} {S : Set (Y × P)} (E : P → P → Prop) (a b : S) : Prop :=
  a.val.1 = b.val.1 ∧ E a.val.2 b.val.2

/-- Uniform anchored lookup from a Borel, sectionwise countable family of
actual representatives meeting each class at each anchor. The whole marked
fibers may be uncountable. -/
theorem exists_countable_witness_nat_classifier
    {Y P : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace P] [StandardBorelSpace P]
    {S W : Set (Y × P)} (hW : MeasurableSet W)
    (hc : ∀ y, {p | (y,p) ∈ W}.Countable)
    (E : P → P → Prop) (hE : Equivalence E)
    (hEB : MeasurableSet {v : P × P | E v.1 v.2})
    (hCover : ∀ q : S, ∃ r, (q.val.1,r) ∈ W ∧ E q.val.2 r) :
    ∃ f : S → ℕ, Measurable f ∧
      ∀ a b : S, a.val.1 = b.val.1 → (f a = f b ↔ E a.val.2 b.val.2) := by
  classical
  obtain ⟨G,hGB,hGi,_,hGu⟩ :=
    LusinNovikov.exists_disjoint_injOn_fst_iUnion_eq_of_countable_sections hW hc
  let pro (n : ℕ) (v : G n) : Y := v.val.1
  have hpro (n : ℕ) : MeasurableEmbedding (pro n) := by
    have := (hGB n).standardBorel
    exact Measurable.measurableEmbedding (measurable_fst.comp measurable_subtype_coe)
      (fun a b he => Subtype.ext (hGi n a.property b.property he))
  let D (n : ℕ) : Set S := {q | q.val.1 ∈ range (pro n)}
  have hD (n : ℕ) : MeasurableSet (D n) :=
    (hpro n).measurableSet_range.preimage (measurable_fst.comp measurable_subtype_coe)
  let pick (n : ℕ) (a : D n) : G n :=
    (hpro n).equivRange.symm ⟨a.val.val.1,a.property⟩
  have hpick (n : ℕ) : Measurable (pick n) :=
    (hpro n).equivRange.symm.measurable.comp
      ((measurable_fst.comp (measurable_subtype_coe.comp measurable_subtype_coe)).subtype_mk)
  have hfst (n : ℕ) (a : D n) : (pick n a).val.1 = a.val.val.1 := by
    simpa only [pick, MeasurableEmbedding.equivRange_apply, pro] using
      congrArg Subtype.val ((hpro n).equivRange.apply_symm_apply
        ⟨a.val.val.1,a.property⟩)
  let A (n : ℕ) : Set S := Subtype.val '' {a : D n | E a.val.val.2 (pick n a).val.2}
  have hA (n : ℕ) : MeasurableSet (A n) := by
    apply (MeasurableEmbedding.subtype_coe (hD n)).measurableSet_image'
    exact hEB.preimage
      ((measurable_snd.comp (measurable_subtype_coe.comp measurable_subtype_coe)).prodMk
        (measurable_snd.comp (measurable_subtype_coe.comp (hpick n))))
  have hspec (n : ℕ) (q : S) :
      q ∈ A n ↔ ∃ r, (q.val.1,r) ∈ G n ∧ E q.val.2 r := by
    constructor
    · rintro ⟨a,ha,rfl⟩
      have hg := (pick n a).property
      have hpair : (pick n a).val = (a.val.val.1,(pick n a).val.2) := Prod.ext (hfst n a) rfl
      exact ⟨(pick n a).val.2,hpair ▸ hg,ha⟩
    · rintro ⟨r,hr,he⟩
      let a : D n := ⟨q,⟨⟨(q.val.1,r),hr⟩,rfl⟩⟩
      have hpair : (pick n a).val = (q.val.1,r) :=
        hGi n (pick n a).property hr (hfst n a)
      refine ⟨a, ?_,rfl⟩
      change E q.val.2 (pick n a).val.2
      rwa [hpair]
  have hsome (q : S) : ∃ n, q ∈ A n := by
    obtain ⟨r,hr,her⟩ := hCover q
    have hq : (q.val.1,r) ∈ ⋃ n, G n := by simpa only [hGu] using hr
    obtain ⟨n,hn⟩ := mem_iUnion.mp hq
    exact ⟨n,(hspec n q).mpr ⟨r,hn,her⟩⟩
  let f (q : S) := Nat.find (hsome q)
  refine ⟨f,measurable_find hsome hA,fun a b hab => ?_⟩
  constructor
  · intro h
    obtain ⟨r,hr,har⟩ := (hspec (f a) a).mp (Nat.find_spec (hsome a))
    obtain ⟨u,hu,hbu⟩ := (hspec (f b) b).mp (Nat.find_spec (hsome b))
    rw [← h] at hu
    have hru : r = u := congrArg Prod.snd (hGi (f a) hr hu hab)
    exact hE.trans har (hE.symm (hru.symm ▸ hbu))
  · intro h
    have hfwd (n : ℕ) : a ∈ A n ↔ b ∈ A n := by
      rw [hspec,hspec]
      constructor
      · rintro ⟨r,hr,he⟩
        exact ⟨r,hab ▸ hr,hE.trans (hE.symm h) he⟩
      · rintro ⟨r,hr,he⟩
        exact ⟨r,hab.symm ▸ hr,hE.trans h he⟩
    exact le_antisymm (Nat.find_min' (hsome a) ((hfwd (f b)).mpr (Nat.find_spec (hsome b))))
      (Nat.find_min' (hsome b) ((hfwd (f a)).mp (Nat.find_spec (hsome a))))

/-- Uniform anchored lookup for countable sections of an arbitrary Borel
anchor domain. The anchor space itself can be uncountable and lookups are
not given as an extra hypothesis. The classifier is even natural-valued. -/
theorem exists_countable_section_nat_classifier
    {Y P : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace P] [StandardBorelSpace P]
    {S : Set (Y × P)} (hS : MeasurableSet S)
    (hc : ∀ y, {p | (y,p) ∈ S}.Countable)
    (E : P → P → Prop) (hE : Equivalence E)
    (hEB : MeasurableSet {v : P × P | E v.1 v.2}) :
    ∃ f : S → ℕ, Measurable f ∧
      ∀ a b : S, a.val.1 = b.val.1 → (f a = f b ↔ E a.val.2 b.val.2) :=
  exists_countable_witness_nat_classifier hS hc E hE hEB
    (fun q => ⟨q.val.2,q.property,hE.refl _⟩)

end InvariantsUniversality.AnchorLookup

end

