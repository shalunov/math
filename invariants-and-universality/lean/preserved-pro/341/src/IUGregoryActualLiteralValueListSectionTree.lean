import IUGregoryActualBaireClosedSectionTrees
import IUGregoryActualClosedForbiddenSquareBank

namespace InvariantsUniversality.GregoryFragment.ClosedCodeWitness
open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.OpenJoining1042.ClosedTrees
open scoped Classical Topology

def squareAgrees (n : ℕ) (x y : ValueList) : Prop :=
  ∀ i<n,∀ j<n,x i j=y i j

def actualSquareRead (n : ℕ) (x : ValueList) : Fin n→Fin n→Bool :=
  fun i j=>x i.val j.val

theorem actualSquareRead_iff (n : ℕ) (x y : ValueList) :
    actualSquareRead n x=actualSquareRead n y↔squareAgrees n x y := by
  constructor
  · intro h i hi j hj
    exact congrFun (congrFun h ⟨i,hi⟩) ⟨j,hj⟩
  · intro h
    funext i j
    exact h i.val i.isLt j.val j.isLt

theorem actualSquareRead_fibre_clopen (n : ℕ) (q : Fin n→Fin n→Bool) :
    IsClopen {p : ValueList | actualSquareRead n p=q} := by
  have e : {p : ValueList | actualSquareRead n p=q} =
      ⋂ i : Fin n,⋂ j : Fin n,{p : ValueList | p i.val j.val=q i j} := by
    ext p
    simp only [mem_ofPred_eq,mem_iInter]
    exact ⟨fun h i j=>congrFun (congrFun h i) j,fun h=>funext fun i=>funext (h i)⟩
  rw [e]
  exact isClopen_iInter_of_finite fun i=>isClopen_iInter_of_finite fun j=>
    (isClopen_discrete ({q i j} : Set Bool)).preimage
      ((continuous_apply j.val).comp (continuous_apply i.val))

def HasFiniteObstructions (R : ValueList→Baire→Prop) : Prop :=
  ∀ x z,¬R x z→∃ n,∀ y w,
    (squareAgrees n x y ∧ (∀ i<n,z i=w i))→¬R y w

theorem isClosed_of_finite_obstructions {R : ValueList→Baire→Prop}
    (finite : HasFiniteObstructions R) : IsClosed {p : ValueList×Baire | R p.1 p.2} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨x,z⟩ hn
  obtain ⟨n,obstruction⟩ := finite x z hn
  let U : Set ValueList := {y | actualSquareRead n y=actualSquareRead n x}
  let V : Set Baire := {w | finitePrefix w n=finitePrefix z n}
  have hU : IsOpen U := (actualSquareRead_fibre_clopen n _).isOpen
  have hV : IsOpen V := (gregory_prefix_fiber_clopen n _).isOpen
  have hn : U×ˢV∈𝓝 (x,z) := (hU.prod hV).mem_nhds ⟨rfl,rfl⟩
  refine Filter.mem_of_superset hn ?_
  rintro ⟨y,w⟩ ⟨hy,hw⟩
  change actualSquareRead n y=actualSquareRead n x at hy
  change finitePrefix w n=finitePrefix z n at hw
  exact obstruction y w ⟨(actualSquareRead_iff _ _ _).mp hy.symm,
    fun i hi=>((prefix_equiv z w n).mp hw i hi).symm⟩

def literalSectionCarrier (R : Set (ValueList×Baire)) (x : ValueList) (w : Address) : Prop :=
  w=[] ∨ ∃ y z, (y,z)∈R ∧ squareAgrees w.length x y ∧ finitePrefix z w.length=w

def literalSectionTree {R : Set (ValueList×Baire)} (x : ValueList) : RootedTree where
  carrier := {w | literalSectionCarrier R x w}
  root := Or.inl rfl
  parent w i h := by
    rcases h with nil|⟨y,z,mem,agree,read⟩
    · simp at nil
    · have leLen : w.length≤(w++[i]).length := by simp
      right
      refine ⟨y,z,mem,fun a ha b hb=>agree a (ha.trans_le leLen) b (hb.trans_le leLen),?_⟩
      have h := congrArg (List.take w.length) read
      rw [prefix_take z _ _ leLen] at h
      simpa using h

private theorem constantSectionClopen {X : Type*} [TopologicalSpace X] (P : Prop) :
    IsClopen {_x : X | P} := by
  by_cases h : P
  · simpa only [h,Set.ofPred_true] using (isClopen_univ : IsClopen (univ : Set X))
  · simpa only [h,Set.ofPred_false] using (isClopen_empty : IsClopen (∅ : Set X))

theorem literalSectionTree_node_clopen {R : Set (ValueList×Baire)} (w : Address) :
    IsClopen {x : ValueList | w∈(literalSectionTree (R:=R) x).carrier} := by
  let U (q : Fin w.length→Fin w.length→Bool) : Set ValueList :=
    {_x | w=[] ∨ ∃ y z,(y,z)∈R ∧ actualSquareRead w.length y=q ∧ finitePrefix z w.length=w}
  have eq : {x : ValueList | w∈(literalSectionTree (R:=R) x).carrier} =
      {x : ValueList | x∈U (actualSquareRead w.length x)} := by
    ext x
    constructor
    · rintro (h|⟨y,z,mem,agree,read⟩)
      · exact Or.inl h
      · exact Or.inr ⟨y,z,mem,((actualSquareRead_iff _ _ _).mpr agree).symm,read⟩
    · rintro (h|⟨y,z,mem,agree,read⟩)
      · exact Or.inl h
      · exact Or.inr ⟨y,z,mem,(actualSquareRead_iff _ _ _).mp agree.symm,read⟩
  rw [eq]
  exact select_clopen (actualSquareRead w.length) (actualSquareRead_fibre_clopen _) U
    (fun _=>constantSectionClopen _)

theorem literalSectionTree_branch_iff {R : Set (ValueList×Baire)} (closed : IsClosed R)
    (x : ValueList) (z : Baire) : Branch (literalSectionTree (R:=R) x) z ↔ (x,z)∈R := by
  constructor
  · intro branch
    by_contra bad
    obtain ⟨b,hb,cover⟩ := exists_squareCylinder_inside (closed.isOpen_compl.mem_nhds bad)
    let k := b.width+1
    have length : (finitePrefix z k).length=k := List.length_ofFn
    rcases branch k with nil|⟨y,v,good,hq,read⟩
    · have empty : k=0 := length.symm.trans (congrArg List.length nil)
      exact (Nat.succ_ne_zero b.width) empty
    · rw [length] at hq read
      have vEq := (prefix_equiv z v k).mp read
      have inside : b.matches y v :=
        ⟨fun i j=>(hq i.val (i.isLt.trans (Nat.lt_succ_self _)) j.val
          (j.isLt.trans (Nat.lt_succ_self _))).symm.trans (hb.1 i j),
          fun i=>(vEq i.val (i.isLt.trans (Nat.lt_succ_self _))).trans (hb.2 i)⟩
      exact cover y v inside good
  · intro good n
    right
    refine ⟨x,z,good,fun _ _ _ _=>rfl,?_⟩
    simp [finitePrefix]

end InvariantsUniversality.GregoryFragment.ClosedCodeWitness

#print axioms InvariantsUniversality.GregoryFragment.ClosedCodeWitness.literalSectionTree_branch_iff
