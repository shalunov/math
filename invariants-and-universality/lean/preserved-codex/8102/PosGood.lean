import PosSmall
import PosChain

open Set
namespace FD

noncomputable def splitAtN (X : ℕ → Type) [∀ i, TopologicalSpace (X i)] (n : ℕ) :=
  cut (X := X) (Iio_union_Ici (a := n)).symm (Iio_disjoint_Ici le_rfl)

noncomputable def extendN (X : ℕ → Type) [∀ i, TopologicalSpace (X i)] {n m : ℕ} (l : n < m) :=
  cut (X := X) (Iio_union_Ico_eq_Iio l.le).symm
    ((Iio_disjoint_Ici le_rfl).mono_right Ico_subset_Ici_self)

variable {X : ℕ → Type} [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)] (D : Small X)

def Good (W : Set (Part X univ)) (n : ℕ) :=
  {r : Part X (Iio n) | ¬ D.N (Ici n) {t | (splitAtN X n).symm (r,t) ∈ W}}

def T (W O : Set (Part X univ)) {n m : ℕ} (l : n < m) (r : Part X (Iio n)) :=
  {s : Part X (Ico n m) | (extendN X l).symm (r,s) ∈ boxes O m ∩ Good D W m}

theorem good_test {W : Set (Part X univ)} (hw : MeasurableSet W) (n : ℕ) :
    MeasurableSet (Good D W n) ∧ (D.N univ W ↔ D.N (Iio n) (Good D W n)) := by
  obtain ⟨hb, he⟩ := D.sec (Iio_union_Ici (a := n)).symm (Iio_disjoint_Ici le_rfl)
    ((splitAtN X n).symm.measurable hw)
  refine ⟨hb, ?_⟩
  change D.N univ (splitAtN X n ⁻¹' ((splitAtN X n).symm ⁻¹' W)) ↔ _ at he
  have h : splitAtN X n ⁻¹' ((splitAtN X n).symm ⁻¹' W) = W := by
    ext
    simp
  rw [h] at he
  exact he

theorem T_borel {W : Set (Part X univ)} (hw : MeasurableSet W) (O : Set (Part X univ))
    {n m : ℕ} (l : n < m) :
    MeasurableSet {p : Part X (Iio n) × Part X (Ico n m) | p.2 ∈ T D W O l p.1} := by
  have hb : MeasurableSet (boxes O m) := isOpen_interior.measurableSet
  exact (extendN X l).symm.measurable (hb.inter (good_test D hw m).1)

/-- In the tail after a good prefix, split off a finite block. The union over
the possible lengths covers the whole witness section by openness. -/
theorem exists_T {W O : Set (Part X univ)} (hw : MeasurableSet W) (ho : IsOpen O)
    (inc : W ⊆ O) {n : ℕ} {r : Part X (Iio n)} (hr : r ∈ Good D W n) :
    ∃ m, ∃ l : n < m, ¬ D.N (Ico n m) (T D W O l r) := by
  classical
  by_contra! h
  let x (t : Part X (Ici n)) := (splitAtN X n).symm (r,t)
  let F (m : Ioi n) := {t | x t ∈ W ∧ pre m.val (x t) ∈ boxes O m.val}
  apply hr
  refine D.mono (T := ⋃ m, F m) ?_ (D.union fun m => ?_)
  · intro t ht
    obtain ⟨m, l, hm⟩ := exists_boxes ho (inc ht) n
    exact mem_iUnion.mpr ⟨⟨m,l⟩, ht, hm⟩
  · obtain ⟨m, l⟩ := m
    change n < m at l
    let e := (Ico_union_Ici_eq_Ici l.le).symm
    have d : Disjoint (Ico n m) (Ici m) :=
      (Iio_disjoint_Ici le_rfl).mono_left Ico_subset_Iio_self
    let R (p : Part X (Ico n m) × Part X (Ici m)) := (extendN X l).symm (r,p.1)
    let S := {p | R p ∈ boxes O m ∧ (splitAtN X m).symm (R p,p.2) ∈ W}
    have hR : Measurable R := (extendN X l).symm.measurable.comp
      (measurable_const.prodMk measurable_fst)
    have hb : MeasurableSet (boxes O m) := isOpen_interior.measurableSet
    have hs : MeasurableSet S := (hR hb).inter
      ((hR.prodMk measurable_snd) ((splitAtN X m).symm.measurable hw))
    refine D.mono (T := cut e d ⁻¹' S) ?_ ((D.sec e d hs).2.mpr (D.mono ?_ (h m l)))
    · rintro t ⟨ht, hp⟩
      have hx := (splitAtN X n).apply_symm_apply (r,t)
      have ht' : ((splitAtN X n) (x t)).2 = t := congrArg Prod.snd hx
      have he : R (cut e d t) = pre m (x t) := by
        apply (extendN X l).injective
        unfold R
        rw [Homeomorph.apply_symm_apply]
        exact Prod.ext (congrArg Prod.fst hx).symm
          (congrArg (fun z => (cut e d z).1) ht').symm
      have hy : (splitAtN X m).symm (R (cut e d t),(cut e d t).2) = x t := by
        apply (splitAtN X m).injective
        rw [Homeomorph.apply_symm_apply]
        exact Prod.ext he (congrArg (fun z => (cut e d z).2) ht').symm
      exact ⟨he.symm ▸ hp, hy.symm ▸ ht⟩
    · intro s hs'
      refine ⟨?_, fun hg => hs' (D.mono (fun _ ht => ht.2) hg)⟩
      by_contra hn
      apply hs'
      refine D.mono ?_ (D.empty _)
      exact fun _ ht => (hn ht.1).elim

#print axioms good_test
#print axioms T_borel
#print axioms exists_T

end FD
