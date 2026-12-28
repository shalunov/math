import IUGraphing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
A finite sum inside varying fibers is measurable when equality of codes,
membership and the summands are measurable. The enumerators may repeat
arbitrarily. The lemma does not require a Borel space of fibers or a
Borel transversal of any equivalence relation.
-/
noncomputable section
open scoped Classical
open Finset Weiss
namespace IUMedian

section
variable {I K : Type*}

def Presents (e : K → I) (s : Finset I) (T : Finset K) :=
  (∀ i ∈ T, e i ∈ s) ∧
  (∀ j, e j ∈ s → ∃ i ∈ T, e i = e j) ∧
  (∀ i ∈ T, ∀ j ∈ T, e i = e j → i = j)

theorem presentation (e : K → I) (s : Finset I) (onto : ∀ a ∈ s, ∃ i, e i = a) :
    ∃ T : Finset K, Presents e s T := by
  choose f hf using (fun x : ↥s => onto x.val x.property)
  refine ⟨s.attach.image f,?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    rw [hf]
    exact x.property
  · intro i hi
    let a : ↥s := ⟨e i,hi⟩
    exact ⟨f a,mem_image_of_mem _ (mem_attach s a),hf a⟩
  · intro i hi j hj eq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    rw [hf,hf] at eq
    exact congrArg _ (Subtype.ext eq)

theorem Presents.sum_eq {e : K → I} {s : Finset I} {T : Finset K} (h : Presents e s T)
    (onto : ∀ a ∈ s, ∃ i, e i = a) {R : Type*} [AddCommMonoid R] (w : I → R) :
    ∑ i ∈ T, w (e i) = ∑ a ∈ s, w a := by
  apply sum_bij (fun i _ => e i) h.1 h.2.2
  · intro a ha
    obtain ⟨j,rfl⟩ := onto a ha
    obtain ⟨i,hi,he⟩ := h.2.1 j ha
    exact ⟨i,hi,he⟩
  · intros; rfl

end

variable {Y : Type*} [MeasurableSpace Y] {I : Y → Type*} {K : Type*} [Countable K]

theorem sum_codes (e : ∀ y, K → I y) (s : ∀ y, Finset (I y))
    {R : Type*} [AddCommMonoid R] [MeasurableSpace R] [MeasurableAdd₂ R] (w : ∀ y, I y → R)
    (onto : ∀ y, ∀ a ∈ s y, ∃ i, e y i = a)
    (eq : ∀ i j, Borel (fun y => e y i = e y j))
    (mem : ∀ i, Borel (fun y => e y i ∈ s y)) (mw : ∀ i, Measurable (fun y => w y (e y i))) :
    Measurable (fun y => ∑ a ∈ s y, w y a) := by
  have good (T : Finset K) : Borel (fun y => Presents (e y) (s y) T) := by
    refine (borel_all fun i => (borel_const (i ∈ T)).imp (mem i)).and ?_
    refine (borel_all fun j => (mem j).imp (borel_ex fun i =>
      (borel_const (i ∈ T)).and (eq i j))).and ?_
    exact borel_all fun i => (borel_const (i ∈ T)).imp (borel_all fun j =>
      (borel_const (j ∈ T)).imp ((eq i j).imp (borel_const (i = j))))
  have m (T : Finset K) : Measurable (fun y => ∑ i ∈ T, w y (e y i)) :=
    T.measurable_sum (f:=fun i y => w y (e y i)) (fun i _ => mw i)
  intro S hS
  refine (borel_ex fun T => (good T).and (Borel.comp (p:=fun z => z ∈ S) hS (m T))).congr ?_
  intro y
  constructor
  · rintro ⟨T,ht,h⟩
    change (∑ a ∈ s y, w y a) ∈ S
    rwa [← ht.sum_eq (onto y) (w y)]
  · intro h
    obtain ⟨T,ht⟩ := presentation (e y) (s y) (onto y)
    refine ⟨T,ht,?_⟩
    rwa [ht.sum_eq (onto y) (w y)]

theorem expandAll (e : ∀ y, K → I y) (onto : ∀ y, Function.Surjective (e y))
    {p : ∀ y, I y → Prop} (hp : ∀ i, Borel (fun y => p y (e y i))) :
    Borel (fun y => ∀ z, p y z) :=
  (borel_all hp).congr (fun y => (onto y).forall.symm)

theorem expandEx (e : ∀ y, K → I y) (onto : ∀ y, Function.Surjective (e y))
    {p : ∀ y, I y → Prop} (hp : ∀ i, Borel (fun y => p y (e y i))) :
    Borel (fun y => ∃ z, p y z) :=
  (borel_ex hp).congr (fun y => (onto y).exists.symm)

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {G : SimpleGraph X}
  (B : BG G)
include B

theorem BG.sum {R : Type*} [AddCommMonoid R] [MeasurableSpace R] [MeasurableAdd₂ R]
    {v : Y → X} (hv : Measurable v) (s : Y → Finset X) (w : Y → X → R)
    (hs : ∀ y z, z ∈ s y → G.Reachable (v y) z)
    (hm : Borel (fun z : Y × X => z.2 ∈ s z.1))
    (hw : Measurable (fun z : Y × X => w z.1 z.2)) :
    Measurable (fun y => ∑ z ∈ s y, w y z) :=
  sum_codes (I:=fun _ => X) (fun y i => B.atIndex i (v y)) s w
    (fun y z h => (B.index_iff _ _).mp (hs y z h))
    (fun i j => borel_equal.pull ((B.index_meas i).comp hv) ((B.index_meas j).comp hv))
    (fun i => hm.comp (measurable_id.prodMk ((B.index_meas i).comp hv)))
    (fun i => hw.comp (measurable_id.prodMk ((B.index_meas i).comp hv)))

end IUMedian
