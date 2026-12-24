import DJKEmbedding

namespace InvariantsUniversality.HyperfiniteFlips
open Set Function MeasureTheory MeasurableSpace

universe u v
section
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
variable {F : Setoid X}

local instance listNatMeasurable : MeasurableSpace (List ℕ) := ⊤
local instance listNatSingleton : MeasurableSingletonClass (List ℕ) := ⟨fun _ => trivial⟩

theorem measurable_choice_at {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {c : X → ι} (hc : Measurable c)
    {b : ι → X → Y} (hb : ∀ i, Measurable (b i)) :
    Measurable (fun x => b (c x) x) := by
  intro S hS
  have h : (fun x => b (c x) x) ⁻¹' S = ⋃ i, (c ⁻¹' {i}) ∩ (b i ⁻¹' S) := by
    ext x
    simp
  rw [h]
  exact MeasurableSet.iUnion fun i => (hc (measurableSet_singleton i)).inter (hb i hS)

def rowRead (d : DJK.PresentedRows F) (i : ℕ) (x : X) : X :=
  (d.row x)[i]?.getD x

theorem rowRead_eq (d : DJK.PresentedRows F) {i : ℕ} {x y : X}
    (hxy : F x y) (hi : i < (d.row x).length) :
    rowRead d i x = rowRead d i y := by
  have e := d.row_invariant x y hxy
  unfold rowRead
  change d.row x = d.row y at e
  have hy : i < (d.row y).length := e ▸ hi
  simp only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hy,Option.getD_some]
  congr 1

theorem rowRead_measurable (d : DJK.PresentedRows F) (i : ℕ) :
    Measurable (rowRead d i) := by
  have hm : Measurable d.indexList := measurable_to_countable' d.measurable_indexList
  have hb : ∀ l : List ℕ, Measurable (fun x => (l[i]?).elim x (fun j => d.enumerate j x)) :=
    fun l => by cases e : l[i]? with
      | none => exact measurable_id
      | some j => exact d.measurable_enum j
  convert measurable_choice_at hm hb using 1
  funext x
  simp only [rowRead,DJK.PresentedRows.row,List.getElem?_map]
  cases (d.indexList x)[i]? <;> rfl

theorem rowLength_measurable (d : DJK.PresentedRows F) :
    Measurable (fun x => (d.row x).length) := by
  have hm : Measurable d.indexList := measurable_to_countable' d.measurable_indexList
  simpa only [DJK.PresentedRows.row,List.length_map,Function.comp_def] using
    (measurable_of_countable (fun l : List ℕ => l.length)).comp hm

theorem rowRelation_iff (d : DJK.PresentedRows F) (x y : X) :
    F x y ↔ ∃ i < (d.row x).length, rowRead d i x = y := by
  have hm : y ∈ d.row x ↔ F x y := d.mem_row _ _
  rw [← hm,List.mem_iff_getElem?]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,(List.getElem?_eq_some_iff.mp hi).choose,by simp only [rowRead,hi,Option.getD_some]⟩
  · rintro ⟨i,hi,eq⟩
    exact ⟨i, by simpa only [rowRead,List.getElem?_eq_getElem hi,Option.getD_some] using congrArg some eq⟩

#print axioms rowRead_measurable
#print axioms rowRelation_iff
end
end InvariantsUniversality.HyperfiniteFlips
