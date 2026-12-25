import IUGregoryExactPrintedGoodPayloadSections
import IUGregoryActualCanonicalFairRoster

namespace InvariantsUniversality.GregoryFragment
open Set Function Filter Topology MeasureTheory
open InvariantsUniversality.GregoryCollapse InvariantsUniversality.Chapter4.Interval1873Gregory
open scoped Classical Topology

def actualCopies (point : ℕ → Cantor → Cantor) (S : Set Cantor) : Set Cantor :=
  {y | ∃ m : ℕ,∃ x∈S,point m x=y}

structure ActualThreeColumnBank (U : ℕ → Set ValueList) where
  point : ℕ → Cantor → Cantor
  continuous_slice : ∀ m,Continuous (point m)
  independent : Injective (fun p : ℕ × Cantor => point p.1 p.2)
  abundant : ∀ S : Set Cantor,S.Nonempty→∀ V : Set Cantor,IsOpen V → V.Nonempty →
    ∀ F : Set Cantor,F.Finite → ∃ y∈V,y∈actualCopies point S ∧ y∉F
  good : ∀ j (p : CollapseCondition Cantor),
    (∀ i : Fin p.width,∃ m x,point m x=p.read i) →
    IsOpen {z | actualArrayPrefixJoin p.width (p.read,z) ∈ U j} ∧
      Dense {z | actualArrayPrefixJoin p.width (p.read,z) ∈ U j}

theorem actual_threeColumn_bank_exists (U : ℕ → Set ValueList)
    (od : ∀ j,IsOpen (U j) ∧ Dense (U j)) : Nonempty (ActualThreeColumnBank U) := by
  let D : PrintedGoodPayloadRequests := {
    index := ℕ × ℕ
    countable := inferInstance
    arity := Prod.snd
    Tail := fun _ => ValueList
    topologies := fun _ => inferInstance
    second := fun _ => inferInstance
    good := fun p => (actualArrayPrefixHomeo p.2) ⁻¹' U p.1
    hOpen := fun i => (od i.1).1.preimage (actualArrayPrefixHomeo i.2).continuous
    hDense := fun i =>
      (actualArrayPrefixHomeo i.2).isOpenQuotientMap.dense_preimage_iff.mpr (od i.1).2
  }
  let pool (m : ℕ) := printedLookupPool (Nat.unpair m).1
  obtain ⟨Q,inPool,supports⟩ := D.one_bottom_code_supports pool
    (fun m => printedLookupPool_open_nonempty (Nat.unpair m).1)
  let point (m : ℕ) (x : Cantor) : Cantor := Q.encode m 1 (fun _ => x)
  have independent : Injective (fun p : ℕ × Cantor => point p.1 p.2) := by
    intro p r e
    have same : p.1=r.1 := by
      by_contra ne
      have de : (p.1,1)≠(r.1,1) := fun eq => ne (Prod.mk.inj eq).1
      have hp : point p.1 p.2∈range (Q.encode p.1 1) := ⟨fun _=>p.2,rfl⟩
      have hr : point p.1 p.2∈range (Q.encode r.1 1) := ⟨fun _=>r.2,e.symm⟩
      exact (Set.disjoint_left.mp (Q.disjoint_slices _ _ _ _ de)) hp hr
    have val : p.2=r.2 := by
      have h : point p.1 p.2=point p.1 r.2 := by simpa only [same] using e
      exact congrFun (Q.each_injective p.1 1 h) (0 : Fin 1)
    exact Prod.ext same val
  refine ⟨⟨point,fun m => (Q.continuous_slice m 1).comp
    (continuous_pi fun _ => continuous_id),independent,?_,?_⟩⟩
  · intro S hS V hV hNV F hF
    obtain ⟨x,hx⟩ := hS
    obtain ⟨c,hc⟩ := printedLookupPool_refines_every_open V hV hNV
    let e (k : ℕ) := point (Nat.pair c k) x
    have injE : Injective e := by
      intro k k' h
      have hp : (Nat.pair c k,x) = (Nat.pair c k',x) := independent h
      exact (Nat.pair_eq_pair.mp (Prod.mk.inj hp).1).2
    have infE : (range e).Infinite := Set.infinite_range_of_injective injE
    have outside : ∃ y∈range e,y∉F := by
      by_contra not
      apply infE
      apply hF.subset
      intro y hy
      by_contra ne
      exact not ⟨y,hy,ne⟩
    obtain ⟨_,⟨k,rfl⟩,keep⟩ := outside
    have whereX : e k∈printedLookupPool c := by
      simpa only [pool,Nat.unpair_pair] using inPool (Nat.pair c k) 1 (fun _=>x)
    exact ⟨e k,hc whereX,⟨Nat.pair c k,x,hx,rfl⟩,keep⟩
  · intro j p collar
    choose m x read using collar
    let v (i : Fin p.width) (_ : Fin 1) := x i
    have inj : Injective (fun i => Q.encode (m i) 1 (v i)) := by
      intro i k h
      exact p.faithful ((read i).symm.trans (h.trans (read k)))
    have e : (fun i => Q.encode (m i) 1 (v i)) = p.read :=
      funext read
    have hg := supports (j,p.width) m (fun _=>1) v inj
    change IsOpen {z | actualArrayPrefixJoin p.width ((fun i => Q.encode (m i) 1 (v i)),z)∈U j} ∧
      Dense {z | actualArrayPrefixJoin p.width ((fun i => Q.encode (m i) 1 (v i)),z)∈U j} at hg
    simpa only [e] using hg

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_threeColumn_bank_exists
