import NerveCopies

/-! Receiving the singleton case of §2.2.2. Each finite subtuple map
has an actual model graph. There is no given sequence of chosen supports.
Its membership relation is recovered uniformly from the coded degree tests. -/

open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
noncomputable section
namespace IU223
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {M : U} {Z : TransitiveZF M} {α : Type*} {I J : Type} {A : Box Z α}
open scoped Classical
variable {L : ListIndex Z I} {K : ListIndex Z J} {a : Base L} {F : Family L K}

def finiteGraph (L : ListIndex Z I) (s : Finset I) (b : I → U) :=
  ZFSet.range fun i : ↥s => pair (L.box.c i.val) (b i.val)

theorem finiteGraph_mem (L : ListIndex Z I) (s : Finset I) (b : I → U) (i : I) (t : U) :
    pair (L.box.c i) t ∈ finiteGraph L s b ↔ i ∈ s ∧ b i = t := by
  rw [finiteGraph,ZFSet.mem_range]
  constructor
  · rintro ⟨k,h⟩
    have e := ZFSet.pair_injective h
    exact ⟨L.inj e.1 ▸ k.property,L.inj e.1 ▸ e.2⟩
  · exact fun h => ⟨⟨i,h.1⟩,congrArg _ h.2⟩

theorem vfinite (a : Base L) (s : Finset I) :
    V (Re Z) (fun x => finiteGraph L s (draw a x)) := by
  let B := L.box.prod (degrees Z)
  apply V.subset B
  · intro x t h
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
    exact (B.spec _).mpr ⟨(i.val,sample a x i.val),rfl⟩
  have i := (V.fst L.box (degrees Z)).comp (B:=(Re Z).prod B) (r:=Prod.snd) (V.snd _ _)
  have d := (V.snd L.box (degrees Z)).comp (B:=(Re Z).prod B) (r:=Prod.snd) (V.snd _ _)
  have hi := dfinite (K:=L) (j:=fun p : R M × (I × R M) => p.2.1) i s
  have hv := V.degree (x:=fun p : R M × (I × R M) => sample a p.1 p.2.1)
    (vsample a (x:=Prod.fst) (i:=fun p : R M × (I × R M) => p.2.1) (V.fst _ _) i)
  exact (hi.and (hv.eq d)).congr fun p => (finiteGraph_mem L s (draw a p.1) p.2.1 ((degrees Z).c p.2.2)).symm

def SingletonAt (a : Base L) (F : Family L K) (j : J) (s : Finset I) :=
  ∃ g ∈ M, (∀ v u w, pair v u ∈ g → pair v w ∈ g → u = w) ∧
    Full fun x => pair (finiteGraph L s (draw a x)) (out a F j x) ∈ g ∧
      ∀ i, i ∈ s ↔ degreeLE M (draw a x i) (out a F j x)

def Singletons (Z : TransitiveZF M) : Prop :=
  ∀ {ι : Type} {κ : Type} {B : ListIndex Z ι} {C : ListIndex Z κ}
    (a : Base B) (F : Family B C) (j : κ), ∃ s, SingletonAt a F j s

theorem factors_of_graph {j : J} {s : Finset I} (h : SingletonAt a F j s) :
    Factors (observe a F j) (slots L s) := by
  obtain ⟨g,hg,unique,hx⟩ := h
  have hv := (vfinite a s).pairing (observe a F j).coded
  refine ⟨_,hv.mem (V.const hg),hx.mono (fun _ t => t.1),?_⟩
  intro x y ex ey eq
  have hxy : finiteGraph L s (draw a x) = finiteGraph L s (draw a y) := by
    unfold finiteGraph
    apply congrArg ZFSet.range
    funext i
    have e := eq (L.slot i.val) (Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩)
    simp only [draw,sample,e]
  apply unique _ _ _ ex
  rwa [hxy]

theorem supports_of_singletons (Q : FairRules Z)
    (h : ∀ j, ∃ s, SingletonAt a F j s) : ∃ S, Supports a F S := by
  choose S hS using h
  have e (j : J) : Full fun x => ∀ i, i ∈ S j ↔ lower (sample a x i) (out a F j x) := by
    obtain ⟨_,_,_,t⟩ := hS j
    exact t.mono fun _ hx i => (hx.2 i).trans (degreeLE_deg _ _)
  refine ⟨S,?_,fun j => factors_of_graph (hS j),e⟩
  let B := K.box.prod L.box
  have r := vsample a (A:=B.prod (Re Z)) (x:=Prod.snd) (i:=fun p => p.1.2)
    (V.snd _ _) ((V.snd K.box L.box).up _)
  have o := vout a F (A:=B.prod (Re Z)) (x:=Prod.snd) (j:=fun p => p.1.1)
    (V.snd _ _) ((V.fst K.box L.box).up _)
  have d := dlower (r:=fun p : (J × I) × R M => sample a p.2 p.1.2) r o
  apply (Q.sections d).congr
  rintro ⟨j,i⟩
  constructor
  · intro k
    obtain ⟨_,l,m⟩ := full_nonempty Q ((e j).both Z k)
    exact (l i).mpr m
  · exact fun hi => (e j).mono fun _ hx => (hx i).mp hi

end IU223
