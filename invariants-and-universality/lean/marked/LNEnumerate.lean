module

public import LNGraphs

@[expose] public section

open Set Function MeasureTheory

namespace LusinNovikov

/-- Total Borel enumeration in every nonempty countable Borel section. Empty
graphs cause no problem: an undefined list slot is filled from the first
graph whose domain contains the parameter. Repetitions are allowed. -/
theorem exists_total_borel_enumerator {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {P : Set (X × Y)}
    (hP : MeasurableSet P) (hcount : ∀ x, {y | (x,y) ∈ P}.Countable)
    (hne : ∀ x, ∃ y, (x,y) ∈ P) :
    ∃ e : ℕ → X → Y, (∀ n, Measurable (e n)) ∧
      ∀ x y, (x,y) ∈ P ↔ ∃ n, e n x = y := by
  classical
  obtain ⟨G,hGm,hGi,_,hGu⟩ := exists_disjoint_injOn_fst_iUnion_eq_of_countable_sections hP hcount
  let pro (n : ℕ) (p : G n) : X := p.val.1
  have hEmbed (n : ℕ) : MeasurableEmbedding (pro n) := by
    have := (hGm n).standardBorel
    exact Measurable.measurableEmbedding (measurable_fst.comp measurable_subtype_coe)
      (fun _ _ h => Subtype.ext (hGi n (Subtype.property _) (Subtype.property _) h))
  let D (n : ℕ) : Set X := range (pro n)
  have hDm (n) : MeasurableSet (D n) := (hEmbed n).measurableSet_range
  have hDall : ⋃ n, D n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨y,hy⟩ := hne x
    rw [← hGu] at hy
    obtain ⟨n,hn⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨n,⟨⟨(x,y),hn⟩,rfl⟩⟩
  let r (n : ℕ) (x : D n) : Y := ((hEmbed n).equivRange.symm x).val.2
  have hrm (n : ℕ) : Measurable (r n) :=
    measurable_snd.comp (measurable_subtype_coe.comp (hEmbed n).equivRange.symm.measurable)
  have hrg (n : ℕ) (x : D n) : (x.val,r n x) ∈ G n := by
    let p := (hEmbed n).equivRange.symm x
    have hp : p.val.1 = x.val :=
      by simpa only [p, MeasurableEmbedding.equivRange_apply, pro] using
        congrArg Subtype.val ((hEmbed n).equivRange.apply_symm_apply x)
    change (x.val,p.val.2) ∈ G n
    rw [← hp]
    exact p.property
  have hrval (n : ℕ) (x : D n) : (x.val,r n x) ∈ P := by
    rw [← hGu]
    exact mem_iUnion.mpr ⟨n,hrg n x⟩
  let D0 := disjointed D
  have hD0u : ⋃ n, D0 n = univ := by dsimp [D0]; rwa [iUnion_disjointed]
  let r0 (n : ℕ) (x : D0 n) : Y := r n ⟨x.val,disjointed_subset D n x.property⟩
  have hR0m (n : ℕ) : Measurable (r0 n) :=
    (hrm n).comp (measurable_subtype_coe.subtype_mk)
  have hR0agree (i j : ℕ) (x : X) (hi : x ∈ D0 i) (hj : x ∈ D0 j) :
      r0 i ⟨x,hi⟩ = r0 j ⟨x,hj⟩ := by
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · exact False.elim (Set.disjoint_left.mp (disjoint_disjointed D hij) hi hj)
  let pick : X → Y := liftCover D0 r0 hR0agree hD0u
  have hpickm : Measurable pick :=
    measurable_liftCover D0 (MeasurableSet.disjointed hDm) r0 hR0m hR0agree hD0u
  have hpick (x : X) : (x,pick x) ∈ P := by
    have hm : x ∈ ⋃ n, D0 n := hD0u.symm ▸ mem_univ x
    obtain ⟨n,hn⟩ := mem_iUnion.mp hm
    have he : pick x = r0 n ⟨x,hn⟩ := liftCover_of_mem hn
    rw [he]
    exact hrval n ⟨x,disjointed_subset D n hn⟩
  let e (n : ℕ) (x : X) : Y := if h : x ∈ D n then r n ⟨x,h⟩ else pick x
  have hem (n : ℕ) : Measurable (e n) :=
    (hrm n).dite (hpickm.comp measurable_subtype_coe) (hDm n)
  refine ⟨e,hem,?_⟩
  intro x y
  constructor
  · intro hxy
    rw [← hGu] at hxy
    obtain ⟨n,hgn⟩ := mem_iUnion.mp hxy
    have hDn : x ∈ D n := ⟨⟨(x,y),hgn⟩,rfl⟩
    refine ⟨n,?_⟩
    have hh : (x,r n ⟨x,hDn⟩) = (x,y) := hGi n (hrg n ⟨x,hDn⟩) hgn rfl
    simpa [e,hDn] using congrArg Prod.snd hh
  · rintro ⟨n,rfl⟩
    by_cases hn : x ∈ D n
    · simpa [e,hn] using hrval n ⟨x,hn⟩
    · simpa [e,hn] using hpick x

private theorem measurable_nat_lookup {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {e : ℕ → X → Y} (he : ∀ n, Measurable (e n))
    {k : X → ℕ} (hk : Measurable k) :
    Measurable (fun x => e (k x) x) := by
  intro S hS
  have h : (fun x => e (k x) x) ⁻¹' S = ⋃ n, (k ⁻¹' {n}) ∩ (e n ⁻¹' S) := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨k x,rfl,hx⟩
    · intro hx
      obtain ⟨n,hn,hm⟩ := mem_iUnion.mp hx
      change e (k x) x ∈ S
      rw [show k x = n from hn]
      exact hm
  rw [h]
  exact .iUnion (fun n => (hk (measurableSet_singleton n)).inter (he n hS))

/-- Reanchoring domain: two equivalent raw anchors and an index at the first. -/
abbrev ReanchorDomain {X : Type*} (F : X → X → Prop) :=
  {p : X × X × ℕ // F p.1 p.2.1}

/-- Uniform Borel class enumerations together with jointly Borel reanchoring
to the least code of the identical actual class member. -/
theorem exists_borel_class_enumerator_and_reanchor {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] (F : X → X → Prop) (hF : Equivalence F)
    (hB : MeasurableSet {p : X × X | F p.1 p.2}) (hC : ∀ x, {y | F x y}.Countable) :
    ∃ (e : ℕ → X → X) (r : ReanchorDomain F → ℕ),
      (∀ n, Measurable (e n)) ∧ (∀ x y, F x y ↔ ∃ n, e n x = y) ∧
      Measurable r ∧
      ∀ p : ReanchorDomain F,
        e (r p) p.val.2.1 = e p.val.2.2 p.val.1 ∧
          ∀ j, e j p.val.2.1 = e p.val.2.2 p.val.1 → r p ≤ j := by
  classical
  let P : Set (X × X) := {p | F p.1 p.2}
  obtain ⟨e,hem,her⟩ := exists_total_borel_enumerator (P := P) hB hC (fun x => ⟨x,hF.refl x⟩)
  let val (p : ReanchorDomain F) : X := e p.val.2.2 p.val.1
  have hval : Measurable val :=
    measurable_nat_lookup (fun n => (hem n).comp (measurable_fst.comp measurable_subtype_coe))
      (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))
  have hex (p : ReanchorDomain F) : ∃ j, e j p.val.2.1 = val p :=
    (her p.val.2.1 (val p)).mp <|
      hF.trans (hF.symm p.property) ((her _ _).mpr ⟨_,rfl⟩)
  let r (p : ReanchorDomain F) : ℕ := Nat.find (hex p)
  have hrm : Measurable r :=
    measurable_find hex (fun j =>
      measurableSet_eq_fun
        ((hem j).comp (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe))) hval)
  exact ⟨e,r,hem,her,hrm,fun p => ⟨Nat.find_spec (hex p),fun j hj => Nat.find_min' (hex p) hj⟩⟩

end LusinNovikov

end
