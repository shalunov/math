import IUCantorHaarDyadicSectionsStock

namespace InvariantsUniversality.Chapter4.Eggleston
open Set Filter Topology MeasureTheory MeasurableSpace ProbabilityTheory Function
open JPCube (fairHaar)
open scoped Classical Topology ProbabilityTheory ENNReal
noncomputable section

abbrev OddTape := (Cantor × Cantor) × Cantor

def oddTapeLaw : Measure OddTape := (fairHaar.prod fairHaar).prod fairHaar

instance : IsProbabilityMeasure oddTapeLaw := by
  unfold oddTapeLaw
  infer_instance

def oddFourth (p : OddTape) : Cantor :=
  fun k => cantorBitXor (!(cantorBitXor (p.1.1 k) (p.1.2 k))) (p.2 k)

def oddChild (i : Fin 4) (p : OddTape) : Cantor :=
  ![p.1.1, p.1.2, p.2, oddFourth p] i

def oddPair (i j : Fin 4) (p : OddTape) : Cantor × Cantor :=
  (oddChild i p, oddChild j p)

theorem oddChild_both_bits (p : OddTape) (k : ℕ) (b : Bool) :
    ∃ i : Fin 4, oddChild i p k = b := by
  have h : ∀ a c d e : Bool, ∃ i : Fin 4,
      ![a,c,d,cantorBitXor (!(cantorBitXor a c)) d] i=e := by decide
  obtain ⟨i, hi⟩ := h (p.1.1 k) (p.1.2 k) (p.2 k) b
  refine ⟨i, ?_⟩
  fin_cases i <;> simpa [oddChild,oddFourth] using hi

private structure FullTapeMap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y]
    (μ : Measure X) (ν : Measure Y) (f : X → Y) : Prop where
  law : MeasurePreserving f μ ν
  continuous : Continuous f
  openMap : IsOpenMap f
  onto : Surjective f

private theorem FullTapeMap.comp {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} {f : X→Y} {g : Y→Z}
    (hg : FullTapeMap ν ρ g) (hf : FullTapeMap μ ν f) :
    FullTapeMap μ ρ (g ∘ f) :=
  ⟨hg.law.comp hf.law,hg.continuous.comp hf.continuous,hg.openMap.comp hf.openMap,
    hg.onto.comp hf.onto⟩

private theorem FullTapeMap.prod {X Y Z W : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} {σ : Measure W}
    [SFinite μ] [SFinite ρ] [Nonempty Y] [Nonempty W] {f : X→Y} {g : Z→W}
    (hf : FullTapeMap μ ν f) (hg : FullTapeMap ρ σ g) :
    FullTapeMap (μ.prod ρ) (ν.prod σ) (Prod.map f g) :=
  ⟨hf.law.prod hg.law,hf.continuous.prodMap hg.continuous,hf.openMap.prodMap hg.openMap,
    Prod.map_surjective.mpr ⟨hf.onto,hg.onto⟩⟩

private theorem fst_full {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν] :
    FullTapeMap (μ.prod ν) μ Prod.fst :=
  ⟨measurePreserving_fst,continuous_fst,isOpenMap_fst,Prod.fst_surjective⟩

private theorem snd_full {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [SFinite ν] :
    FullTapeMap (μ.prod ν) ν Prod.snd :=
  ⟨measurePreserving_snd,continuous_snd,isOpenMap_snd,Prod.snd_surjective⟩

private theorem id_full {X : Type*} [MeasurableSpace X] [TopologicalSpace X] (μ : Measure X) :
    FullTapeMap μ μ id := ⟨MeasurePreserving.id μ,continuous_id,(fun U hU => by simpa only [image_id] using hU),surjective_id⟩

private theorem swap_full :
    FullTapeMap (fairHaar.prod fairHaar) (fairHaar.prod fairHaar) Prod.swap :=
  ⟨Measure.measurePreserving_swap, (Homeomorph.prodComm Cantor Cantor).continuous,
    (Homeomorph.prodComm Cantor Cantor).isOpenMap, Prod.swap_surjective⟩

private theorem continuous_oddFourth : Continuous oddFourth := by
  apply continuous_pi
  intro k
  have hh : Continuous (fun a : (Bool×Bool)×Bool =>
      cantorBitXor (!(cantorBitXor a.1.1 a.1.2)) a.2) := continuous_of_discreteTopology
  have ht : Continuous (fun p : OddTape => ((p.1.1 k,p.1.2 k),p.2 k)) :=
    (((continuous_apply k).comp continuous_fst.fst).prodMk
      ((continuous_apply k).comp continuous_fst.snd)).prodMk
      ((continuous_apply k).comp continuous_snd)
  exact hh.comp ht

private def oddSkew : OddTape ≃ₜ OddTape where
  toFun p := (p.1,oddFourth p)
  invFun p := (p.1,oddFourth p)
  left_inv p := by
    have h : ∀ a b : Bool, cantorBitXor a (cantorBitXor a b) = b := by decide
    exact Prod.ext rfl (funext fun k => h _ _)
  right_inv p := by
    have h : ∀ a b : Bool, cantorBitXor a (cantorBitXor a b) = b := by decide
    exact Prod.ext rfl (funext fun k => h _ _)
  continuous_toFun := continuous_fst.prodMk continuous_oddFourth
  continuous_invFun := continuous_fst.prodMk continuous_oddFourth

private theorem oddSkew_full : FullTapeMap oddTapeLaw oddTapeLaw oddSkew := by
  refine ⟨?_,oddSkew.continuous,oddSkew.isOpenMap,oddSkew.surjective⟩
  change MeasurePreserving (fun p : OddTape => (p.1,oddFourth p))
    ((fairHaar.prod fairHaar).prod fairHaar) ((fairHaar.prod fairHaar).prod fairHaar)
  apply (MeasurePreserving.id (fairHaar.prod fairHaar)).skew_product
    (g := fun (p : Cantor × Cantor) (x : Cantor) => fun k=> cantorBitXor (!(cantorBitXor (p.1 k) (p.2 k))) (x k))
  · exact continuous_oddFourth.measurable
  · exact Eventually.of_forall fun p => JPCube.fairHaar_translate
      (fun k=> !(cantorBitXor (p.1 k) (p.2 k)))

private def oddRotate : OddTape ≃ₜ OddTape :=
  (Homeomorph.prodComm (Cantor × Cantor) Cantor).trans
    (Homeomorph.prodAssoc Cantor Cantor Cantor).symm

private theorem oddRotate_full : FullTapeMap oddTapeLaw oddTapeLaw oddRotate := by
  refine ⟨?_,oddRotate.continuous,oddRotate.isOpenMap,oddRotate.surjective⟩
  exact (MeasurePreserving.symm MeasurableEquiv.prodAssoc
      (measurePreserving_prodAssoc fairHaar fairHaar fairHaar)).comp
    Measure.measurePreserving_swap

private theorem odd01 :
    FullTapeMap oddTapeLaw (fairHaar.prod fairHaar) (oddPair 0 1) :=
  fst_full (fairHaar.prod fairHaar) fairHaar

private theorem odd02 :
    FullTapeMap oddTapeLaw (fairHaar.prod fairHaar) (oddPair 0 2) :=
  (fst_full fairHaar fairHaar).prod (id_full fairHaar)

private theorem odd12 :
    FullTapeMap oddTapeLaw (fairHaar.prod fairHaar) (oddPair 1 2) :=
  (snd_full fairHaar fairHaar).prod (id_full fairHaar)

private theorem odd03 :
    FullTapeMap oddTapeLaw (fairHaar.prod fairHaar) (oddPair 0 3) :=
  odd02.comp oddSkew_full

private theorem odd13 :
    FullTapeMap oddTapeLaw (fairHaar.prod fairHaar) (oddPair 1 3) :=
  odd12.comp oddSkew_full

private theorem odd23 :
    FullTapeMap oddTapeLaw (fairHaar.prod fairHaar) (oddPair 2 3) := by
  have h : oddPair 0 3 ∘ (oddRotate : OddTape → OddTape) = oddPair 2 3 := by
    funext p
    change (p.2,oddFourth ((p.2,p.1.1),p.1.2)) = (p.2,oddFourth p)
    refine Prod.ext ?_ ?_
    · rfl
    · funext k
      have hB : ∀ a b c : Bool,
        cantorBitXor (!(cantorBitXor c a)) b = cantorBitXor (!(cantorBitXor a b)) c := by decide
      exact hB _ _ _
  rw [← h]
  exact odd03.comp oddRotate_full

private theorem oddPair_swap {i j : Fin 4}
    (h : FullTapeMap oddTapeLaw (fairHaar.prod fairHaar) (oddPair i j)) :
    FullTapeMap oddTapeLaw (fairHaar.prod fairHaar) (oddPair j i) :=
  swap_full.comp h

private theorem oddPair_full (i j : Fin 4) (h : i≠j) :
    FullTapeMap oddTapeLaw (fairHaar.prod fairHaar) (oddPair i j) := by
  fin_cases i <;> fin_cases j <;>
    first | contradiction | exact odd01 | exact odd02 | exact odd03 |
      exact odd12 | exact odd13 | exact odd23 | exact oddPair_swap odd01 |
      exact oddPair_swap odd02 | exact oddPair_swap odd03 | exact oddPair_swap odd12 |
      exact oddPair_swap odd13 | exact oddPair_swap odd23

theorem oddPair_preserving {i j : Fin 4} (h : i≠j) :
    MeasurePreserving (oddPair i j) oddTapeLaw (fairHaar.prod fairHaar) :=
  (oddPair_full i j h).law

theorem oddPair_open {i j : Fin 4} (h : i≠j) : IsOpenMap (oddPair i j) :=
  (oddPair_full i j h).openMap

theorem oddPair_surjective {i j : Fin 4} (h : i≠j) : Surjective (oddPair i j) :=
  (oddPair_full i j h).onto

theorem oddPair_continuous {i j : Fin 4} (h : i≠j) : Continuous (oddPair i j) :=
  (oddPair_full i j h).continuous

private theorem exists_odd_index_distinct (i : Fin 4) : ∃ j : Fin 4, i≠j := by
  fin_cases i <;> decide

theorem oddChild_preserving (i : Fin 4) :
    MeasurePreserving (oddChild i) oddTapeLaw fairHaar := by
  obtain ⟨j,hj⟩ := exists_odd_index_distinct i
  exact measurePreserving_fst.comp (oddPair_preserving hj)

theorem oddChild_open (i : Fin 4) : IsOpenMap (oddChild i) := by
  obtain ⟨j,hj⟩ := exists_odd_index_distinct i
  exact isOpenMap_fst.comp (oddPair_open hj)

theorem oddChild_surjective (i : Fin 4) : Surjective (oddChild i) := by
  obtain ⟨j,hj⟩ := exists_odd_index_distinct i
  exact Prod.fst_surjective.comp (oddPair_surjective hj)

theorem oddChild_continuous (i : Fin 4) : Continuous (oddChild i) := by
  obtain ⟨j,hj⟩ := exists_odd_index_distinct i
  exact continuous_fst.comp (oddPair_continuous hj)

#print axioms oddChild_both_bits
#print axioms oddPair_preserving
#print axioms oddPair_open
#print axioms oddChild_preserving

end
end InvariantsUniversality.Chapter4.Eggleston
