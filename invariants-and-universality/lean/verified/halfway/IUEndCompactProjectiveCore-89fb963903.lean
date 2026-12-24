import IUEndCompactUniversalTree

open Set Function Filter MeasureTheory Topology
open scoped Classical Topology
namespace InvariantsUniversality.Chapter18
noncomputable section

scoped instance endCompact_bool_polish : PolishSpace Bool := by
  have h : Continuous Bool.toNat := continuous_of_discreteTopology
  have inj : Injective Bool.toNat := by decide
  exact (h.isClosedEmbedding inj).polishSpace

/-- Standard boldface projective level: a projection of a coanalytic
relation using Baire reals. -/
def EndCompactSigmaTwo {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ B : Set (X×EndCompactBaire),AnalyticSet Bᶜ ∧ S=Prod.fst '' B

def EndCompactPiTwo {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  EndCompactSigmaTwo Sᶜ

theorem endCompact_analytic_union {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : AnalyticSet A) (hB : AnalyticSet B) : AnalyticSet (A∪B) := by
  have eu : A∪B=⋃ b : Bool,cond b A B := by
    ext x
    constructor
    · rintro (h|h)
      · exact mem_iUnion.2 ⟨true,h⟩
      · exact mem_iUnion.2 ⟨false,h⟩
    · intro h
      rcases mem_iUnion.1 h with ⟨_|_,hh⟩
      · exact Or.inr hh
      · exact Or.inl hh
  rw [eu]
  exact AnalyticSet.iUnion (fun b=>by cases b <;> assumption)

def endCompactBaireToReal (z : EndCompactBaire) (n : ℕ) : Bool :=
  endCompactSpike (z (Nat.unpair n).1) (Nat.unpair n).2

theorem endCompactBaireToReal_continuous : Continuous endCompactBaireToReal := by
  apply continuous_pi
  intro n
  exact (continuous_of_discreteTopology (f:=fun k : ℕ=>endCompactSpike k (Nat.unpair n).2)).comp
    (continuous_apply (Nat.unpair n).1)

theorem endCompactBaireToReal_marker (z : EndCompactBaire) (i j : ℕ) :
    endCompactBaireToReal z (Nat.pair i j)=true ↔ j=z i := by
  simp [endCompactBaireToReal,Nat.unpair_pair,endCompactSpike_truth]

theorem endCompactBaireToReal_injective : Injective endCompactBaireToReal := by
  intro x y eq
  funext i
  exact (endCompactBaireToReal_marker y i (x i)).1
    ((congrFun eq (Nat.pair i (x i))).symm.trans ((endCompactBaireToReal_marker x i (x i)).2 rfl))

theorem endCompactBaireToReal_range :
    range endCompactBaireToReal={x : EndCompactReal | ∀ i,∃! j,x (Nat.pair i j)=true} := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩ i
    exact ⟨z i,(endCompactBaireToReal_marker z i _).2 rfl,
      fun j h=>(endCompactBaireToReal_marker z i j).1 h⟩
  · intro h
    change ∀ i,∃! j,x (Nat.pair i j)=true at h
    choose z hz uniq using h
    refine ⟨z,funext fun n=>?_⟩
    obtain ⟨i,j,eq⟩ : ∃ i j,Nat.pair i j=n := ⟨_,_,Nat.pair_unpair n⟩
    subst n
    cases e : x (Nat.pair i j) with
    | false =>
      apply Bool.eq_false_of_not_eq_true
      intro h
      have je := (endCompactBaireToReal_marker z i j).1 h
      subst j
      exact Bool.noConfusion ((hz i).symm.trans e)
    | true => exact (endCompactBaireToReal_marker z i j).2 (uniq i j e)

theorem endCompactBaireToReal_borelRange : MeasurableSet (range endCompactBaireToReal) := by
  rw [endCompactBaireToReal_range]
  have e : {x : EndCompactReal | ∀ i,∃! j,x (Nat.pair i j)=true} =
      ⋂ i : ℕ,⋃ j : ℕ,{x : EndCompactReal | x (Nat.pair i j)=true} ∩
        ⋂ k : ℕ,if k=j then Set.univ else {x : EndCompactReal | x (Nat.pair i k)=false} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,mem_iUnion,mem_inter_iff]
    refine forall_congr' (fun i=>⟨?_,?_⟩)
    · rintro ⟨j,hj,uniq⟩
      refine ⟨j,hj,fun k=>?_⟩
      split
      · exact mem_univ _
      · rename_i ne
        exact Bool.eq_false_of_not_eq_true (fun h=>ne (uniq k h))
    · rintro ⟨j,hj,uniq⟩
      refine ⟨j,hj,fun k hk=>?_⟩
      by_contra ne
      have e := uniq k
      rw [ite_eq_right ne] at e
      exact Bool.noConfusion (hk.symm.trans e)
  rw [e]
  refine MeasurableSet.iInter fun i=>MeasurableSet.iUnion fun j=>?_ 
  have ck (k : ℕ) : Continuous (fun x : EndCompactReal=>x (Nat.pair i k)) := continuous_apply _
  refine ((isClosed_singleton (x:=true)).preimage (ck j)).measurableSet.inter
    (MeasurableSet.iInter fun k=>?_ )
  split
  · exact MeasurableSet.univ
  · exact ((isClosed_singleton (x:=false)).preimage (ck k)).measurableSet

theorem endCompact_compl_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {B : Set X} {f : X→Y} (inj : Injective f) (cont : Continuous f)
    (rangeB : MeasurableSet (range f)) (hB : AnalyticSet Bᶜ) :
    AnalyticSet (f '' B)ᶜ := by
  have e : (f '' B)ᶜ=f '' Bᶜ ∪ (range f)ᶜ := by
    ext y
    constructor
    · intro hy
      by_cases hr : y∈range f
      · obtain ⟨x,rfl⟩ := hr
        exact Or.inl ⟨x,fun hx=>hy ⟨x,hx,rfl⟩,rfl⟩
      · exact Or.inr hr
    · rintro (⟨x,hx,rfl⟩|h)
      · rintro ⟨z,hz,he⟩
        exact hx ((inj he) ▸ hz)
      · rintro ⟨x,_,rfl⟩
        exact h (mem_range_self x)
  rw [e]
  exact endCompact_analytic_union (hB.image_of_continuous cont) rangeB.compl.analyticSet

/-- Turn the Baire witness into a binary witness without creating extra
solutions: invalid binary codes are explicitly outside the relation. -/
theorem endCompact_sigmaTwo_binaryWitness {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {S : Set X} (hS : EndCompactSigmaTwo S) :
    ∃ B : Set (X×EndCompactReal),AnalyticSet Bᶜ ∧ S=Prod.fst '' B := by
  obtain ⟨B,hB,hS⟩ := hS
  let f : X×EndCompactBaire→X×EndCompactReal := Prod.map id endCompactBaireToReal
  have ci : Continuous f := continuous_id.prodMap endCompactBaireToReal_continuous
  have ii : Injective f := Function.Injective.prodMap injective_id endCompactBaireToReal_injective
  have re : range f=Prod.snd ⁻¹' range endCompactBaireToReal := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      exact mem_range_self q.2
    · rintro ⟨z,hz⟩
      exact ⟨(p.1,z),congrArg (fun x=>(p.1,x)) hz⟩
  have rm : MeasurableSet (range f) := re.symm ▸ measurable_snd endCompactBaireToReal_borelRange
  refine ⟨f '' B,endCompact_compl_image ii ci rm hB,?_⟩
  rw [hS,image_image]
  rfl

theorem endCompact_sigmaTwo_image_input {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : Set X} {e : X→Y} (ci : Continuous e) (ii : Injective e) (rm : MeasurableSet (range e))
    (hS : EndCompactSigmaTwo S) : EndCompactSigmaTwo (e '' S) := by
  obtain ⟨B,hB,hS⟩ := hS
  let f : X×EndCompactBaire→Y×EndCompactBaire := Prod.map e id
  have re : range f=Prod.fst ⁻¹' range e := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      exact mem_range_self q.1
    · rintro ⟨z,hz⟩
      exact ⟨(z,p.2),congrArg (fun x=>(x,p.2)) hz⟩
  refine ⟨f '' B,endCompact_compl_image (ii.prodMap injective_id) (ci.prodMap continuous_id)
    (re.symm ▸ measurable_fst rm) hB,?_⟩
  rw [hS,image_image,image_image]
  rfl

theorem endCompact_analytic_closed_projection {X : Type*} [TopologicalSpace X] [T2Space X]
    {S : Set X} (hs : AnalyticSet S) :
    ∃ C : Set (X×EndCompactBaire),IsClosed C ∧ S=Prod.fst '' C := by
  rw [MeasureTheory.AnalyticSet] at hs
  rcases hs with rfl|⟨f,hf,hr⟩
  · exact ⟨∅,isClosed_empty,by simp⟩
  · let C : Set (X×EndCompactBaire) := Prod.swap ⁻¹' f.graph
    refine ⟨C,hf.isClosed_graph.preimage continuous_swap,?_⟩
    rw [← hr]
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨(f z,z),rfl,rfl⟩
    · rintro ⟨⟨p,z⟩,h,rfl⟩
      exact ⟨z,h⟩

#print axioms endCompact_sigmaTwo_binaryWitness
#print axioms endCompact_analytic_closed_projection
end
end InvariantsUniversality.Chapter18
