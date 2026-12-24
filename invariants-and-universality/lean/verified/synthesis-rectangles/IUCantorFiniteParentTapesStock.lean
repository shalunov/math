import IUCantorOddParityTapeStock
import IUCantorHaarCylinderSamplingStock
import IUCantorSplittingFusionStock
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Homeomorph.Lemmas

namespace InvariantsUniversality.Chapter4.Eggleston
open Set Filter Topology MeasureTheory MeasurableSpace ProbabilityTheory Function
open JPCube (fairHaar)
open scoped Classical Topology ProbabilityTheory ENNReal
noncomputable section

theorem fillCantorPrefix_mem (n : ℕ) (a b : Cantor) :
    fillCantorPrefix n a b∈PiNat.cylinder a n :=
  PiNat.mem_cylinder_iff.mpr fun i hi => by simp [fillCantorPrefix,hi]

def fillCantorPrefixHomeomorph (n : ℕ) (a : Cantor) : Cantor ≃ₜ PiNat.cylinder a n where
  toFun b := ⟨fillCantorPrefix n a b,fillCantorPrefix_mem n a b⟩
  invFun b := dropCantorPrefix n b.val
  left_inv b := by
    funext i
    simp [dropCantorPrefix,fillCantorPrefix,show ¬i+n<n by omega]
  right_inv b := Subtype.ext (fill_drop_cantorPrefix_of_mem n a b.val b.property)
  continuous_toFun := (fillCantorPrefix_continuous n a).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun i => continuous_apply (i+n)).comp continuous_subtype_val

theorem fillCantorPrefix_open (n : ℕ) (a : Cantor) : IsOpenMap (fillCantorPrefix n a) :=
  (PiNat.isOpen_cylinder (fun _=>Bool) a n).isOpenMap_subtype_val.comp
    (fillCantorPrefixHomeomorph n a).isOpenMap

theorem fillCantorPrefix_preserving (n : ℕ) (a : Cantor) :
    MeasurePreserving (fillCantorPrefix n a) fairHaar (haarCylinderProbability n a) :=
  ⟨(fillCantorPrefix_continuous n a).measurable,map_fill_fairHaar n a⟩

private theorem haar_singleton_eq (x y : Cantor) :
    fairHaar {x}=fairHaar {y} := by
  let t : Cantor := fun i => cantorBitXor (x i) (y i)
  have me := measurable_cantorXorShift t
  have hxy : cantorXorShift t ⁻¹' {y} = {x} := by
    ext a
    simp only [mem_preimage,mem_singleton_iff]
    have h : ∀ a b c : Bool, cantorBitXor (cantorBitXor a b) c=b ↔ c=a := by decide
    exact ⟨fun e => funext fun i => (h _ _ _).mp (congrFun e i),
      fun e => funext fun i => (h _ _ _).mpr (congrFun e i)⟩
  rw [←hxy,←Measure.map_apply me (measurableSet_singleton y)]
  exact congrArg (fun μ : Measure Cantor => μ {y}) (JPCube.fairHaar_translate t)

instance haar_cantor_nullSingletonClass : NullSingletonClass fairHaar := by
  refine ⟨fun x => ?_⟩
  by_contra hx
  let z : ℕ → Cantor := fun n k => decide (k=n)
  have hz : Injective z := by
    intro i j hij
    by_contra h
    have he := congrFun hij i
    simp [z,h] at he
  let U : ℕ → Set Cantor := fun n => {z n}
  have hU : Pairwise (Disjoint on U) := fun i j hij =>
    disjoint_singleton.mpr (hz.ne hij)
  have hmass : fairHaar (⋃ n,U n) = ∞ := by
    rw [measure_iUnion hU (fun n=>measurableSet_singleton (z n))]
    simp only [U,haar_singleton_eq (z _) x]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hx
  exact measure_ne_top fairHaar _ hmass

instance haarCylinderProbability_nullSingletonClass (n : ℕ) (a : Cantor) :
    NullSingletonClass (haarCylinderProbability n a) := by
  refine ⟨fun x => ?_⟩
  simp [haarCylinderProbability,Measure.smul_apply]

abbrev ParentOddTapes (I : Type*) := I→OddTape

def parentOddTapeLaw (I : Type*) [Fintype I] : Measure (ParentOddTapes I) :=
  Measure.pi (fun _ : I => oddTapeLaw)

instance (I : Type*) [Fintype I] : IsProbabilityMeasure (parentOddTapeLaw I) := by
  unfold parentOddTapeLaw
  infer_instance

private def parentSplit {I : Type*} (a : I) :
    ParentOddTapes I ≃ₜ (Subtype (fun i=>i=a)→OddTape) × (Subtype (fun i=>i≠a)→OddTape) :=
  Homeomorph.piEquivPiSubtypeProd (fun i=>i=a) (fun _=>OddTape)

set_option linter.style.haveILetI false in
private theorem parentEval_pair_preserving {I : Type*} [Fintype I] {a b : I}
    (hab : a≠b) :
    MeasurePreserving (fun ω : ParentOddTapes I => (ω a,ω b))
      (parentOddTapeLaw I) (oddTapeLaw.prod oddTapeLaw) := by
  letI : Fintype {i : I // i=a} := Subtype.fintype (fun i=>i=a)
  letI : Fintype {i : I // ¬i=a} := Subtype.fintype (fun i=>¬i=a)
  let m := fun _ : I => oddTapeLaw
  let T := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => OddTape) (fun i=>i=a)
  have hT := measurePreserving_piEquivPiSubtypeProd m (fun i=>i=a)
  let a' : {i // i=a} := ⟨a,rfl⟩
  let b' : {i // i≠a} := ⟨b,Ne.symm hab⟩
  exact ((measurePreserving_eval (fun _=>oddTapeLaw) a').prod
    (measurePreserving_eval (fun _=>oddTapeLaw) b')).comp
    (show MeasurePreserving T (parentOddTapeLaw I) _ from hT)

private theorem parentEval_pair_open {I : Type*} {a b : I} (hab : a≠b) :
    IsOpenMap (fun ω : ParentOddTapes I => (ω a,ω b)) := by
  let a' : {i // i=a} := ⟨a,rfl⟩
  let b' : {i // i≠a} := ⟨b,Ne.symm hab⟩
  exact ((isOpenMap_eval (X:=fun _=>OddTape) a').prodMap
    (isOpenMap_eval (X:=fun _=>OddTape) b')).comp (parentSplit a).isOpenMap

/-- Four real children per old anchor, driven by a finite pool of independent parent tapes. -/
def freshCantorChild {I : Type*} (L : ℕ) (a : I→Cantor) (u : I×Fin 4)
    (ω : ParentOddTapes I) : Cantor :=
  fillCantorPrefix L (a u.1) (oddChild u.2 (ω u.1))

theorem freshCantorChild_mem {I : Type*} (L : ℕ) (a : I→Cantor) (u : I×Fin 4)
    (ω : ParentOddTapes I) :
    freshCantorChild L a u ω∈PiNat.cylinder (a u.1) L :=
  fillCantorPrefix_mem L (a u.1) (oddChild u.2 (ω u.1))

theorem freshCantorChild_both_bits {I : Type*} (L : ℕ) (a : I→Cantor) (v : I)
    (ω : ParentOddTapes I) {k : ℕ} (hk : L≤k) (b : Bool) :
    ∃ j : Fin 4, freshCantorChild L a (v,j) ω k=b := by
  obtain ⟨j,hj⟩ := oddChild_both_bits (ω v) (k-L) b
  exact ⟨j,by simpa [freshCantorChild,fillCantorPrefix,not_lt.mpr hk] using hj⟩

theorem freshCantorChild_preserving {I : Type*} [Fintype I] (L : ℕ) (a : I→Cantor) (u : I×Fin 4) :
    MeasurePreserving (freshCantorChild L a u) (parentOddTapeLaw I) (haarCylinderProbability L (a u.1)) :=
  (fillCantorPrefix_preserving L (a u.1)).comp
    ((oddChild_preserving u.2).comp (measurePreserving_eval (fun _=>oddTapeLaw) u.1))

theorem freshCantorChild_continuous {I : Type*} (L : ℕ) (a : I→Cantor) (u : I×Fin 4) :
    Continuous (freshCantorChild L a u) :=
  (fillCantorPrefix_continuous L (a u.1)).comp ((oddChild_continuous u.2).comp (continuous_apply u.1))

theorem freshCantorChild_open {I : Type*} (L : ℕ) (a : I→Cantor) (u : I×Fin 4) :
    IsOpenMap (freshCantorChild L a u) :=
  (fillCantorPrefix_open L (a u.1)).comp ((oddChild_open u.2).comp (isOpenMap_eval u.1))

theorem freshCantorPair_preserving {I : Type*} [Fintype I] (L : ℕ) (a : I→Cantor)
    {u v : I×Fin 4} (huv : u≠v) :
    MeasurePreserving (fun ω => (freshCantorChild L a u ω,freshCantorChild L a v ω))
      (parentOddTapeLaw I) ((haarCylinderProbability L (a u.1)).prod
        (haarCylinderProbability L (a v.1))) := by
  rcases u with ⟨u,i⟩
  rcases v with ⟨v,j⟩
  have hm : MeasurePreserving (fun ω : ParentOddTapes I => (oddChild i (ω u),oddChild j (ω v)))
      (parentOddTapeLaw I) (fairHaar.prod fairHaar) := by
    by_cases h : u=v
    · subst v
      exact (oddPair_preserving (fun h=>huv (congrArg (Prod.mk u) h))).comp
        (measurePreserving_eval (fun _=>oddTapeLaw) u)
    · exact ((oddChild_preserving i).prod (oddChild_preserving j)).comp
        (parentEval_pair_preserving h)
  exact ((fillCantorPrefix_preserving L (a u)).prod
    (fillCantorPrefix_preserving L (a v))).comp hm

theorem freshCantorPair_continuous {I : Type*} (L : ℕ) (a : I→Cantor) (u v : I×Fin 4) :
    Continuous (fun ω => (freshCantorChild L a u ω,freshCantorChild L a v ω)) :=
  (freshCantorChild_continuous L a u).prodMk (freshCantorChild_continuous L a v)

theorem freshCantorPair_open {I : Type*} (L : ℕ) (a : I→Cantor)
    {u v : I×Fin 4} (huv : u≠v) :
    IsOpenMap (fun ω => (freshCantorChild L a u ω,freshCantorChild L a v ω)) := by
  rcases u with ⟨u,i⟩
  rcases v with ⟨v,j⟩
  have ho : IsOpenMap (fun ω : ParentOddTapes I => (oddChild i (ω u),oddChild j (ω v))) := by
    by_cases h : u=v
    · subst v
      exact (oddPair_open (fun h=>huv (congrArg (Prod.mk u) h))).comp (isOpenMap_eval u)
    · exact ((oddChild_open i).prodMap (oddChild_open j)).comp (parentEval_pair_open h)
  exact ((fillCantorPrefix_open L (a u)).prodMap (fillCantorPrefix_open L (a v))).comp ho

def FiniteAnchorAdvance (S T : Finset Cantor) (L : ℕ) : Prop :=
  S ⊆ T ∧
  (∀ x∈T, ∃ a∈S, x∈PiNat.cylinder a L) ∧
  (∀ a∈S, ∀ k≥L, ∀ b : Bool, ∃ x∈T, x∈PiNat.cylinder a L ∧ x k=b)

def freshFinset (S : Finset Cantor) (L : ℕ) (ω : ParentOddTapes (↑S : Type)) : Finset Cantor :=
  (Finset.univ : Finset ((↑S : Type) × Fin 4)).image (fun u=>freshCantorChild L Subtype.val u ω)

theorem freshFinset_hasChild (S : Finset Cantor) (L : ℕ) (ω : ParentOddTapes (↑S : Type))
    (u : (↑S : Type) × Fin 4) : freshCantorChild L Subtype.val u ω∈freshFinset S L ω :=
  Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩

theorem freshFinset_advance (S : Finset Cantor) (L : ℕ) (ω : ParentOddTapes (↑S : Type)) :
    FiniteAnchorAdvance S (S ∪ freshFinset S L ω) L := by
  refine ⟨Finset.subset_union_left,?_,?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact ⟨x,h,PiNat.self_mem_cylinder _ _⟩
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨u.1.val,u.1.property,freshCantorChild_mem L Subtype.val u ω⟩
  · intro a ha k hk b
    obtain ⟨i,hi⟩ := freshCantorChild_both_bits L Subtype.val ⟨a,ha⟩ ω hk b
    let u : (↑S : Type) × Fin 4 := (⟨a,ha⟩,i)
    exact ⟨_,Finset.mem_union_right _ (freshFinset_hasChild S L ω u),
      freshCantorChild_mem L Subtype.val u ω,hi⟩

#print axioms haar_cantor_nullSingletonClass
#print axioms freshCantorPair_preserving
#print axioms freshCantorPair_open

end
end InvariantsUniversality.Chapter4.Eggleston
