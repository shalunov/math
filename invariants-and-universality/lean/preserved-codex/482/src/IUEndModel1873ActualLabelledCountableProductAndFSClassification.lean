import IUWholePrefixClassUpper
import IU482JumpPrefix

open Set Function MeasureTheory Ordinal
open scoped Classical

namespace InvariantsUniversality.EndModel
open Chapter4.Interval HomogeneousHost
open HomogeneousHost.Scott (Diagram Isomorphic)

universe u v w

def labelledRelationDiagram (p : ℕ × Diagram) (t : List ℕ) (k : ℕ) : Bool :=
  if k.unpair.1 = 0 then decide (p.1 = k.unpair.2) else p.2 t k.unpair.2

theorem labelledRelationDiagram_measurable : Measurable labelledRelationDiagram := by
  apply measurable_pi_iff.mpr
  intro t
  apply measurable_pi_iff.mpr
  intro k
  by_cases h : k.unpair.1 = 0
  · simp only [labelledRelationDiagram,ite_eq_left h]
    exact (measurable_of_countable (fun n : ℕ => decide (n = k.unpair.2))).comp measurable_fst
  · simp only [labelledRelationDiagram,ite_eq_right h]
    have mt : Measurable (fun p : ℕ × Diagram => p.2 t) :=
      (measurable_pi_apply t).comp measurable_snd
    exact (measurable_pi_apply k.unpair.2).comp mt

theorem labelledRelationDiagram_same_coordinate (p q : ℕ × Diagram) :
    Isomorphic (labelledRelationDiagram p) (labelledRelationDiagram q) ↔
      p.1 = q.1 ∧ Isomorphic p.2 q.2 := by
  constructor
  · rintro ⟨e,h⟩
    have htag := congrFun (h []) (Nat.pair 0 p.1)
    have ht : (true : Bool) = decide (q.1 = p.1) := by
      simpa [labelledRelationDiagram] using htag
    refine ⟨(of_decide_eq_true ht.symm).symm, e,fun t => funext fun k => ?_⟩
    have hk := congrFun (h t) (Nat.pair 1 k)
    simpa [labelledRelationDiagram] using hk
  · rintro ⟨htag,e,he⟩
    refine ⟨e, fun t => funext fun k => ?_⟩
    by_cases h : k.unpair.1 = 0
    · simp only [labelledRelationDiagram,ite_eq_left h,htag]
    · simpa only [labelledRelationDiagram,ite_eq_right h] using congrFun (he t) k.unpair.2

def rawDiagramIso : Setoid Diagram where
  r := Isomorphic
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · intro A
      exact ⟨Equiv.refl _,fun t => by simp⟩
    · rintro A B ⟨e,h⟩
      refine ⟨e.symm,fun t => ?_⟩
      rw [h, List.map_map]
      simp
    · rintro A B C ⟨e,he⟩ ⟨f,hf⟩
      refine ⟨e.trans f,fun t => ?_⟩
      rw [he,hf,List.map_map]
      rfl

def rawLabelledDiagramSetoid : Setoid (ℕ × Diagram) where
  r p q := p.1 = q.1 ∧ rawDiagramIso.r p.2 q.2
  iseqv := ⟨fun p => ⟨rfl,rawDiagramIso.refl p.2⟩,
    fun h => ⟨h.1.symm,rawDiagramIso.symm h.2⟩,
    fun h k => ⟨h.1.trans k.1,rawDiagramIso.trans h.2 k.2⟩⟩

theorem original1873_pull_classifier {X : Type v} {Y : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] {E : Setoid X} {F : Setoid Y}
    (r : X → Y) (m : Measurable r) (h : ∀ x y, E.r x y ↔ F.r (r x) (r y))
    (cls : Scott.Classifiable F) : Scott.Classifiable E := by
  obtain ⟨C,mC,hC⟩ := cls
  exact ⟨C ∘ r,mC.comp m,fun x y => (h x y).trans (hC (r x) (r y))⟩

def actualProductSetoid {X : ℕ → Type v} (E : ∀ n, Setoid (X n)) : Setoid (∀ n, X n) where
  r x y := ∀ n, (E n).r (x n) (y n)
  iseqv := ⟨fun x n => (E n).refl (x n),
    fun h n => (E n).symm (h n),fun h k n => (E n).trans (h n) (k n)⟩

/-- This is the labelled product, not a jump that forgets the index.
Each coordinate is put into the actual jump of tagged diagrams, and
the existential matching index must equal the observed coordinate. -/
theorem original1873_actual_countable_product_classifiable {X : ℕ → Type v}
    [∀ n, MeasurableSpace (X n)] (E : ∀ n, Setoid (X n))
    (cls : ∀ n, Scott.Classifiable (E n)) :
    Scott.Classifiable (actualProductSetoid E) := by
  choose M mM iso using cls
  have tagged : Scott.Classifiable rawLabelledDiagramSetoid :=
    ⟨labelledRelationDiagram,labelledRelationDiagram_measurable,
      fun p q => (labelledRelationDiagram_same_coordinate p q).symm⟩
  let f (x : ∀ n, X n) (n : ℕ) : ℕ × Diagram := (n,M n (x n))
  have mf : Measurable f := by
    apply measurable_pi_iff.mpr
    intro n
    exact measurable_const.prodMk ((mM n).comp (measurable_pi_apply n))
  refine original1873_pull_classifier f mf ?_ (jump_classifiable _ tagged)
  intro x y
  constructor
  · intro h
    exact ⟨fun n => ⟨n,rfl,(iso n _ _).mp (h n)⟩,
      fun n => ⟨n,rfl,(iso n _ _).mp ((E n).symm (h n))⟩⟩
  · intro h n
    obtain ⟨j,hj⟩ := h.1 n
    have eq : n = j := hj.1
    subst j
    exact (iso n _ _).mpr hj.2

def fsRelationAsSetoid (A : Code) : Setoid A.carrier := ⟨A.rel,A.equiv⟩

theorem original1873_actual_FS_classifiable (L : LadderSystem.{u}) (a : Ordinal.{u}) :
    Scott.Classifiable (fsRelationAsSetoid (FS L a)) := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    rw [fs_zero]
    let f (x : Chapter4.Interval.Cantor.carrier) : Diagram := fun _ n => x n
    have mf : Measurable f := by
      apply measurable_pi_iff.mpr
      intro _
      exact measurable_id
    refine ⟨f,mf,fun x y => ⟨?_,?_⟩⟩
    · rintro rfl
      exact rawDiagramIso.refl (f x)
    · rintro ⟨p,h⟩
      exact h []
  | add_one a ih =>
    rw [fs_add_one]
    let A := FS L a
    let D := fsRelationAsSetoid A
    refine original1873_pull_classifier (@id (ℕ → A.carrier)) measurable_id ?_
      (jump_classifiable D ih)
    intro x y
    change ((∀ i, ∃ j, A.rel (x i) (y j)) ∧ (∀ j, ∃ i, A.rel (x i) (y j))) ↔
      ((∀ i, ∃ j, A.rel (x i) (y j)) ∧ (∀ j, ∃ i, A.rel (y j) (x i)))
    constructor
    · intro h
      exact ⟨h.1,fun j => by
        obtain ⟨i,hi⟩ := h.2 j
        exact ⟨i,A.equiv.symm hi⟩⟩
    · intro h
      exact ⟨h.1,fun j => by
        obtain ⟨i,hi⟩ := h.2 j
        exact ⟨i,A.equiv.symm hi⟩⟩
  | limit a ha ih =>
    rw [fs_limit L ha]
    let A (n : ℕ) := FS L (L.stages a ha n).val
    have hc (n : ℕ) : Scott.Classifiable (fsRelationAsSetoid (A n)) :=
      ih _ (L.stages a ha n).property
    exact original1873_actual_countable_product_classifiable (fun n => fsRelationAsSetoid (A n)) hc

#print axioms original1873_actual_countable_product_classifiable
#print axioms original1873_actual_FS_classifiable

end InvariantsUniversality.EndModel
