import IUEndNumberStrictTarget
import IUEndNumberBranches

open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
noncomputable section
universe u

def EndNumberBoundType (L : LadderSystem.{u}) (ell : Ordinal.{u}) (r : ℕ→Ordinal.{u})
    {V : Set (Set EndNumberTree)} : Option V→Type
  | none => (FS L ell).carrier
  | some _ => EndNumberStrictSum L r

instance endNumberBoundMeasurable (L : LadderSystem.{u}) (ell : Ordinal.{u}) (r : ℕ→Ordinal.{u})
    {V : Set (Set EndNumberTree)} (k : Option V) : MeasurableSpace (EndNumberBoundType L ell r k) := by
  cases k
  · exact inferInstanceAs (MeasurableSpace (FS L ell).carrier)
  · exact inferInstanceAs (MeasurableSpace (EndNumberStrictSum L r))

instance endNumberBoundNonempty (L : LadderSystem.{u}) (ell : Ordinal.{u}) (r : ℕ→Ordinal.{u})
    {V : Set (Set EndNumberTree)} (k : Option V) : Nonempty (EndNumberBoundType L ell r k) := by
  cases k
  · exact ⟨(FS L ell).point⟩
  · exact ⟨⟨0,(FS L (r 0)).point⟩⟩

theorem endNumberBoundStandard (L : LadderSystem.{u}) (ell : Ordinal.{u}) (r : ℕ→Ordinal.{u})
    {V : Set (Set EndNumberTree)} (k : Option V) : StandardBorelSpace (EndNumberBoundType L ell r k) := by
  cases k
  · exact fsStandard L ell
  · exact endNumber_strictSum_standardBorel L r

def endNumberBoundQ (L : LadderSystem.{u}) (ell : Ordinal.{u}) (r : ℕ→Ordinal.{u})
    {V : Set (Set EndNumberTree)} : ∀ k : Option V,Chapter1.Relation (EndNumberBoundType L ell r k)
  | none => (FS L ell).rel
  | some _ => endNumberStrictSumRel L r

def endNumberBoundS {V : Set (Set EndNumberTree)} (_ : Option V) : Set EndNumberTree := ∅

def endNumberBoundT {V : Set (Set EndNumberTree)} : Option V→Set EndNumberTree
  | none => Set.univ
  | some U => U.val

theorem endNumberBoundEquivalence (L : LadderSystem.{u}) (ell : Ordinal.{u}) (r : ℕ→Ordinal.{u})
    {V : Set (Set EndNumberTree)} (k : Option V) : Equivalence (endNumberBoundQ L ell r k) := by
  cases k
  · exact (FS L ell).equiv
  · exact endNumber_strictSum_equivalence L r

theorem endNumberBoundBorel (L : LadderSystem.{u}) (ell : Ordinal.{u}) (r : ℕ→Ordinal.{u})
    {V : Set (Set EndNumberTree)} (k : Option V) :
    MeasurableSet {p : EndNumberBoundType L ell r k × EndNumberBoundType L ell r k |
      endNumberBoundQ L ell r k p.1 p.2} := by
  cases k
  · exact fsBorel L ell
  · exact endNumber_strictSum_Borel L r

theorem endNumber_boundSystem_admissible {a ell : Ordinal.{u}} (hc : Countable (Iio a))
    (hEll : ell≤a) (pEll : 0<ell) (L : LadderSystem.{u})
    (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell) (cof : ∀ b<ell,∃ n,b≤r n)
    (V : Set (Set EndNumberTree)) (v : EndNumberTree→Ordinal.{u}) :
    CutAdmissible (a:=a) L (endNumberBoundS (V:=V)) endNumberBoundT (endNumberBoundQ L ell r) v ↔
    (∀ t,v t≤a) ∧ Chapter1.cut v Set.univ≤ell ∧ ∀ U∈V,Chapter1.cut v U<ell := by
  have inc (b : Ordinal.{u}) (hb : b≤a) :
      Chapter1.Reduces (IntervalCode L b).rel (FS L ell).rel ↔ b≤ell := by
    by_cases zero : b=0
    · rw [zero,IntervalCode,ite_eq_left rfl]
      exact ⟨fun _=>zero_le,fun _=>⟨fun _=>(FS L ell).point,measurable_const,fun _ _=>
        ⟨fun _=>(FS L ell).equiv.refl _,fun _=>trivial⟩⟩⟩
    have h := positiveFS_reduces_interval_iff L hc (fsStrictBelow_of_countable hc L)
      (pos_iff_ne_zero.2 zero) hb hEll
    rw [IntervalCode,ite_eq_right pEll.ne'] at h
    rw [IntervalCode,ite_eq_right zero]
    exact h
  constructor
  · intro h
    have cut r := Chapter1.cut_le_height h.1 r
    have test (k : Option V) := h.2 k
    change ∀ k : Option V,Chapter1.Reduces (IntervalCode L (Chapter1.tail (Chapter1.cut v (endNumberBoundT k))
      (Chapter1.cut v ∅))).rel (endNumberBoundQ L ell r k) at test
    have q (k : Option V) : Chapter1.Reduces (IntervalCode L (Chapter1.cut v (endNumberBoundT k))).rel
        (endNumberBoundQ L ell r k) := by
      have t := test k
      rw [Chapter1.cut_empty,Chapter1.tail,Ordinal.sub_zero] at t
      exact t
    exact ⟨h.1,(inc _ (cut Set.univ)).1 (q none),fun U hU=>
      (endNumber_strictSum_allowed hc hEll pEll L r hr cof _).1 ⟨cut U,q (some ⟨U,hU⟩)⟩⟩
  · rintro ⟨hv,h,hs⟩
    refine ⟨hv,?_⟩
    intro i
    change Chapter1.Reduces (IntervalCode L (Chapter1.tail (Chapter1.cut v (endNumberBoundT i))
      (Chapter1.cut v ∅))).rel (endNumberBoundQ L ell r i)
    rw [Chapter1.cut_empty,Chapter1.tail,Ordinal.sub_zero]
    cases i with
    | none => exact (inc _ (h.trans hEll)).2 h
    | some k => exact ((endNumber_strictSum_allowed hc hEll pEll L r hr cof _).2 (hs k.val k.property)).2

def EndNumberBranchFiniteBank (Γ : Set EndNumberBranches) : Set (Set EndNumberTree) :=
  {U | ∀ x∈Γ,(U∩endNumberBranch x).Finite}

/-- The branch vector is genuine at every ordinal position; outside its
own branch it is zero. -/
def endNumberBranchVector (r : ℕ→Ordinal.{u}) (x : EndNumberBranches)
    (t : EndNumberTree) : Ordinal.{u} :=
  if t∈endNumberBranch x then r t.length else 0

theorem endNumberBranchVector_lt {ell : Ordinal.{u}} (pEll : 0<ell)
    (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell) (x : EndNumberBranches) (t : EndNumberTree) :
    endNumberBranchVector r x t<ell := by
  unfold endNumberBranchVector
  split
  · exact hr _
  · exact pEll

theorem endNumberBranchVector_cut_of_finite {ell : Ordinal.{u}} (pEll : 0<ell)
    (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell) (x : EndNumberBranches)
    (U : Set EndNumberTree) (f : (U∩endNumberBranch x).Finite) :
    Chapter1.cut (endNumberBranchVector r x) U<ell := by
  let v := endNumberBranchVector r x
  have less := endNumberBranchVector_lt pEll r hr x
  have bounded (z : Ordinal.{u}) := Chapter1.cut_le_iff (fun t=>(less t).le) U (b:=z)
  by_cases hn : (U∩endNumberBranch x).Nonempty
  · let _ : Finite ↑(U∩endNumberBranch x) := f.to_subtype
    let _ : Nonempty ↑(U∩endNumberBranch x) := hn.to_subtype
    obtain ⟨t,ht⟩ := Finite.exists_max (fun t : ↥(U∩endNumberBranch x)=>v t.val)
    have le : Chapter1.cut v U≤v t.val := bounded _ |>.2 (fun a ha=>by
      by_cases hx : a∈endNumberBranch x
      · exact ht ⟨a,ha,hx⟩
      · simp only [v,endNumberBranchVector,ite_eq_right hx,zero_le])
    exact le.trans_lt (less t.val)
  · have zero : Chapter1.cut v U≤0 := (bounded 0).2 fun t ht=>by
      have hx : ¬t∈endNumberBranch x := fun h=>hn ⟨t,ht,h⟩
      simp only [endNumberBranchVector,ite_eq_right hx,le_rfl]
    exact zero.trans_lt pEll

theorem endNumberBranchVector_cut_of_infinite {ell : Ordinal.{u}} (pEll : 0<ell)
    (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell) (mono : Monotone r) (cof : ∀ b<ell,∃ n,b<r n)
    (x : EndNumberBranches) (U : Set EndNumberTree) (inf : (U∩endNumberBranch x).Infinite) :
    Chapter1.cut (endNumberBranchVector r x) U=ell := by
  let v := endNumberBranchVector r x
  have le := Chapter1.cut_le_height (fun t=>(endNumberBranchVector_lt pEll r hr x t).le) U
  refine le.antisymm (le_of_not_gt fun h=>?_ )
  obtain ⟨n,hn⟩ := cof _ h
  have nz : ∃ m,n≤m ∧ endNumberWord x m∈U := by
    by_contra! h
    apply inf
    apply (Set.finite_range (fun m : Fin n=>endNumberWord x m.val)).subset
    rintro _ ⟨hu,⟨m,rfl⟩⟩
    exact ⟨⟨m,lt_of_not_ge (fun hm=>h m hm hu)⟩,rfl⟩
  obtain ⟨m,hm,hu⟩ := nz
  have value : v (endNumberWord x m)=r m := by
    rw [show v (endNumberWord x m)=r (endNumberWord x m).length by
      unfold v endNumberBranchVector
      rw [ite_eq_left (show endNumberWord x m∈endNumberBranch x from mem_range_self m)],endNumberWord_length]
  have low : v (endNumberWord x m)≤Chapter1.cut v U :=
    Chapter1.le_cut (fun t=>(endNumberBranchVector_lt pEll r hr x t).le) hu
  rw [value] at low
  exact hn.not_ge ((mono hm).trans low)

#print axioms endNumber_boundSystem_admissible
#print axioms endNumberBranchVector_cut_of_finite
#print axioms endNumberBranchVector_cut_of_infinite
end
end InvariantsUniversality.Chapter18
