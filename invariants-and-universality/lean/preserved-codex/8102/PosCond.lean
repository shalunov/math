import PosGood

open Set
namespace FD

variable {X : ℕ → Type} [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    (D : Small X)

/-- Lifting a Borel set to a cylinder preserves and reflects negligibility. -/
theorem cut_cyl {A B C : Set ℕ} (e : A = B ∪ C) (d : Disjoint B C)
    {S : Set (Part X B)} (hs : MeasurableSet S) :
    D.N A {x | (cut e d x).1 ∈ S} ↔ D.N B S := by
  have h : {x | ¬ D.N C {_z : Part X C | x ∈ S}} = S := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx, D.proper C]
    · simp [hx, D.empty C]
  have he := (D.sec e d (measurable_fst hs)).2
  change _ ↔ D.N B {x | ¬ D.N C {_z : Part X C | x ∈ S}} at he
  rw [h] at he
  exact he

theorem cyl_test (h : ℕ) {S : Set (Part X (Iio h))} (hs : MeasurableSet S) :
    D.N univ (pre h ⁻¹' S) ↔ D.N (Iio h) S :=
  cut_cyl D (Iio_union_Ici (a := h)).symm (Iio_disjoint_Ici le_rfl) hs

variable [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)]

/-- Fix any head point, including an exceptional one. First integrate out the
tail from n onward for each intermediate block, then the block from h to n. -/
theorem cond_test {h n m : ℕ} (a : h ≤ n) (l : n < m)
    {S : Set (Part X (Iio n) × Part X (Ico n m))} (hb : MeasurableSet S)
    (hn : ∀ r, D.N (Ico n m) {s | (r,s) ∈ S}) (r : Part X (Iio h)) :
    D.N (Ici h) {t | extendN X l (pre m ((splitAtN X h).symm (r,t))) ∈ S} := by
  let e := (Ico_union_Ici_eq_Ici a).symm
  have d : Disjoint (Ico h n) (Ici n) :=
    (Iio_disjoint_Ici le_rfl).mono_left Ico_subset_Iio_self
  let e' := (Ico_union_Ici_eq_Ici l.le).symm
  have d' : Disjoint (Ico n m) (Ici m) :=
    (Iio_disjoint_Ici le_rfl).mono_left Ico_subset_Iio_self
  let b := cut (X := X) (Iio_union_Ico_eq_Iio a).symm
    ((Iio_disjoint_Ici le_rfl).mono_right Ico_subset_Ici_self)
  let R (s : Part X (Ico h n)) := b.symm (r,s)
  let F (t : Part X (Ici n)) := (cut e' d' t).1
  let U := {p : Part X (Ico h n) × Part X (Ici n) | (R p.1, F p.2) ∈ S}
  have hR : Measurable R := b.symm.measurable.comp measurable_prodMk_left
  have hF : Measurable F := measurable_fst.comp (cut e' d').measurable
  have hu : MeasurableSet U :=
    ((hR.comp measurable_fst).prodMk (hF.comp measurable_snd)) hb
  refine D.mono (T := cut e d ⁻¹' U) ?_ ((D.sec e d hu).2.mpr (D.mono ?_ (D.empty _)))
  · intro t ht
    let x := (splitAtN X h).symm (r,t)
    have hx := (splitAtN X h).apply_symm_apply (r,t)
    have hy : ((splitAtN X h) x).2 = t := congrArg Prod.snd hx
    have he : extendN X l (pre m x) = (R (cut e d t).1, F (cut e d t).2) := by
      apply Prod.ext
      · apply b.injective
        change _ = b (b.symm (r, (cut e d t).1))
        rw [Homeomorph.apply_symm_apply]
        have hh : pre h x = r := congrArg Prod.fst hx
        exact Prod.ext hh (congrArg (fun z => (cut e d z).1) hy)
      · exact congrArg (fun z => F (cut e d z).2) hy
    change (R (cut e d t).1, F (cut e d t).2) ∈ S
    rw [← he]
    exact ht
  · intro s hs
    have hbs : MeasurableSet {z | (R s, z) ∈ S} := measurable_prodMk_left hb
    exact (hs ((cut_cyl D e' d' hbs).mpr (hn (R s)))).elim

#print axioms cut_cyl
#print axioms cyl_test
#print axioms cond_test

end FD
