import Generic

open Set Filter Function
open scoped Classical
namespace Pins
noncomputable section
universe u v x y
variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]

/-- Agreement on generic paths with hitting a downward closed set of conditions. -/
def Nice (f : Path P → Prop) : Prop :=
  ∃ s : Set P, IsLowerSet s ∧ ∀ᶠ a in gen P, f a ↔ a.Hit s

theorem Nice.neg {f : Path P → Prop} (hf : Nice f) : Nice (fun a => ¬ f a) := by
  obtain ⟨s,ls,hs⟩ := hf
  let t : Set P := {p | ∀ q ≤ p, q ∉ s}
  have lt : IsLowerSet t := fun _ _ h ht q hq => ht q (hq.trans h)
  have hd : DenseD (s ∪ t) := by
    refine ⟨ls.union lt,fun p => ?_⟩
    by_cases h : ∃ q ≤ p, q ∈ s
    · obtain ⟨q,hq,h⟩ := h
      exact ⟨q,hq,Or.inl h⟩
    · exact ⟨p,le_rfl,Or.inr fun q hq ha => h ⟨q,hq,ha⟩⟩
  refine ⟨t,lt,?_⟩
  filter_upwards [hs,gen_hit hd] with a ha hit
  rw [ha]
  constructor
  · intro h
    obtain ⟨n,hn | hn⟩ := hit
    · exact (h ⟨n,hn⟩).elim
    · exact ⟨n,hn⟩
  · rintro ⟨i,hi⟩ ⟨j,hj⟩
    exact hi _ (a.down (le_max_left i j)) (ls (a.down (le_max_right i j)) hj)

theorem Nice.ex {ι : Type*} [Countable ι] {f : Path P → ι → Prop}
    (hf : ∀ i, Nice (fun a => f a i)) : Nice (fun a => ∃ i, f a i) := by
  unfold Nice at hf
  choose s ls hs using hf
  refine ⟨⋃ i, s i,isLowerSet_iUnion ls,?_⟩
  filter_upwards [eventually_countable_forall.mpr hs] with a ha
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨n,hn⟩ := (ha i).mp h
    exact ⟨n,mem_iUnion.mpr ⟨i,hn⟩⟩
  · rintro ⟨n,h⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ⟨i,(ha i).mpr ⟨n,hi⟩⟩

/-- The forcing analogue of the Baire property is a sigma algebra. -/
instance pathMeasurable (P : Type u) [Preorder P] : MeasurableSpace (Path P) where
  MeasurableSet' s := Nice (fun a => a ∈ s)
  measurableSet_empty := ⟨∅,isLowerSet_empty,Eventually.of_forall fun a => by simp [Path.Hit]⟩
  measurableSet_compl _ hs := Nice.neg hs
  measurableSet_iUnion s hs := by
    have h := Nice.ex (f := fun a i => a ∈ s i) hs
    simpa only [mem_iUnion] using h

variable {X : Type x} {Y : Type y} [MeasurableSpace X] [MeasurableSpace Y]
def Name (t : Path P → X) : Prop :=
  ∀ s : Set X, MeasurableSet s → Nice (fun a => t a ∈ s)

theorem Name.measurable {t : Path P → X} (ht : Name t) : Measurable t :=
  fun s h => ht s h

theorem name_of_measurable {t : Path P → X} (ht : Measurable t) : Name t :=
  fun _ h => ht h

theorem Name.comp {t : Path P → X} (ht : Name t) {f : X → Y} (hf : Measurable f) :
    Name (fun a => f (t a)) := name_of_measurable (hf.comp ht.measurable)

theorem Name.const (x : X) : Name (fun _ : Path P => x) :=
  name_of_measurable measurable_const

theorem Name.fst {t : Path P → X} (ht : Name t) :
    Name (fun a : Path (P × Q) => t a.fst) := by
  intro s hs
  obtain ⟨u,lu,hu⟩ := ht s hs
  exact ⟨Prod.fst ⁻¹' u,fun _ _ h hy => lu h.1 hy,gen_fst.eventually hu⟩

theorem Name.snd {t : Path Q → X} (ht : Name t) :
    Name (fun a : Path (P × Q) => t a.snd) := by
  intro s hs
  obtain ⟨u,lu,hu⟩ := ht s hs
  exact ⟨Prod.snd ⁻¹' u,fun _ _ h hy => lu h.2 hy,gen_snd.eventually hu⟩

theorem Name.prod {t : Path P → X} {u : Path Q → Y} (ht : Name t) (hu : Name u) :
    Name (fun a : Path (P × Q) => (t a.fst,u a.snd)) :=
  name_of_measurable (ht.fst.measurable.prodMk hu.snd.measurable)

end
end Pins
#print axioms Pins.Name.prod
