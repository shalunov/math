import IU254ActivePatches
import Mathlib.Topology.Baire.BaireMeasurable

open Set Function Filter TopologicalSpace MeasureTheory
open scoped Topology

namespace InvariantsUniversality.LeastSupports.IdealField

variable {X Y ι κ D : Type*} {J : X → Set (Set Y)}

/-- Pull a positive term from a countably indexed cover, using only
the sigma-ideal operations for the ideal at the specified base. -/
theorem positive_cover {I : Type*} [Countable I] [Nonempty I]
    (hJ : SigmaIdealField J) {x : X} {A : Set Y} (hA : A ∉ J x)
    (F : I → Set Y) (hF : A ⊆ ⋃ i, F i) : ∃ i, F i ∉ J x := by
  obtain ⟨e,he⟩ := exists_surjective_nat I
  by_contra h
  apply hA
  apply hJ.down x _ (hJ.unions x (fun n => F (e n))
    (fun n => not_not.1 (fun hn => h ⟨e n,hn⟩)))
  intro y hy
  obtain ⟨i,hi⟩ := mem_iUnion.1 (hF hy)
  obtain ⟨n,rfl⟩ := he i
  exact mem_iUnion.2 ⟨n,hi⟩

abbrev DigitChoice (ι : Type*) := ℕ × (ι → ℕ)

def refinedTargets (V : κ → ℕ → Set Y) (c : κ → DigitChoice ι) (j : κ) := V j (c j).1

def refinedWords (p : κ → ι → Word) (c : κ → DigitChoice ι) (j : κ) (i : ι) :=
  child (p j i) ((c j).2 i)

variable [TopologicalSpace X] [TopologicalSpace Y]
  {base : D → X} {W : Set ((X × Y) × Witness)}
  {cols : D → ι → X} {S : κ → Finset ι} {U : κ → Set Y} {p : κ → ι → Word}
  {V : κ → ℕ → Set Y}

/-- A point at successor rank supplies a digit for each participating
column. The same target point chooses the smaller neighborhood. -/
theorem patch_succ_cover (W : Set ((X × Y) × Witness)) (cols : D → ι → X)
    (S : κ → Finset ι) (p : κ → ι → Word) (hV : ∀ j, U j ⊆ ⋃ n, V j n)
    (a : Ordinal.{0}) (j : κ) (d : D) :
    patch W cols S U p (Order.succ a) j d ⊆
      ⋃ q : DigitChoice ι, patch W cols S (fun l => V l q.1)
        (fun l i => child (p l i) (q.2 i)) a j d := by
  classical
  intro y hy
  obtain ⟨n,hn⟩ := mem_iUnion.1 (hV j hy.1)
  have h (i : ι) : ∃ m, i ∈ S j → (cols d i,y) ∈ stage W a (child (p j i) m) := by
    by_cases hi : i ∈ S j
    · have ht := hy.2 i hi
      rw [stage_succ] at ht
      obtain ⟨m,hm⟩ := mem_iUnion.1 ht.2
      exact ⟨m,fun _ => hm⟩
    · exact ⟨0,fun e => (hi e).elim⟩
  choose f hf using h
  exact mem_iUnion.2 ⟨(n,f),hn,hf⟩

variable [Finite ι]

theorem simultaneous_digits (hJ : SigmaIdealField J) (hV : ∀ j, U j ⊆ ⋃ n, V j n)
    {a : Ordinal.{0}} {d : D} (hd : d ∈ patchTest J base W cols S U p (Order.succ a)) :
    ∃ c : κ → DigitChoice ι, d ∈ patchTest J base W cols S (refinedTargets V c)
      (refinedWords p c) a := by
  have h (j : κ) := positive_cover hJ (hd j) _ (patch_succ_cover W cols S p hV a j d)
  choose c hc using h
  exact ⟨c,hc⟩

/-- One tuple of digits and target indices works on a nonmeager
part of the current base. The rank drops by one. -/
theorem nonmeagre_digits [TopologicalSpace D] [Finite κ]
    (hJ : SigmaIdealField J) (hV : ∀ j, U j ⊆ ⋃ n, V j n)
    {A : Set D} {a : Ordinal.{0}}
    (h : ¬ IsMeagre (A ∩ patchTest J base W cols S U p (Order.succ a))) :
    ∃ c : κ → DigitChoice ι, ¬ IsMeagre (A ∩ patchTest J base W cols S
      (refinedTargets V c) (refinedWords p c) a) := by
  by_contra hn
  apply h
  have hm : ∀ᶠ d in residual D, ∀ c : κ → DigitChoice ι,
      d ∉ A ∩ patchTest J base W cols S (refinedTargets V c) (refinedWords p c) a :=
    eventually_countable_forall.2 fun c => not_not.1 (fun h' => hn ⟨c,h'⟩)
  apply hm.mono
  intro d hd hmem
  obtain ⟨c,hc⟩ := simultaneous_digits hJ hV hmem.2
  exact hd c ⟨hmem.1,hc⟩

#print axioms patch_succ_cover
#print axioms simultaneous_digits
#print axioms nonmeagre_digits

end InvariantsUniversality.LeastSupports.IdealField
