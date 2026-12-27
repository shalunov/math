import TupleBound1794

/-! Every new internal subset of a ground set of size at most K is covered by Q old support codes. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
variable {A O : Obj.{u}}

theorem Producer.old_bound (p : Producer V C R g e k) (le : SetAtMost V a b) :
    SetAtMost (byNames V C g) a b := by
  obtain ⟨_,hf,h⟩ := le
  exact ⟨_,PSet.subset_iff.mp p.old hf,h⟩

theorem Producer.subset_upper (p : Producer V C R g e k)
    (s : SingularData V K M) (q : GroundPower V K Q) (hc : SetAtMost V C K)
    (ha : a ∈ V) (le : SetAtMost V a K) (hs : S ∈ byNames V C g)
    (sub : FullSubsets (byNames V C g) a S) : SetAtMost (byNames V C g) S Q := by
  have l := p.context
  have old := PSet.subset_iff.mp p.old
  obtain ⟨_,ht,cart,H,hh,u,m⟩ := l.power_bound p.collection ha hs sub
  have b := l.d.square_le s.ground (s.square l.d) ha l.c le hc ht cart
  obtain ⟨_,hw,t,_,hf,fn,sur,_⟩ := q.subsets
  have h := l.d.power_le s.ground ht hw hh t u b
  exact l.compose hs (old hh) (old q.ground) m (p.old_bound (l.d.compose hh hw q.ground h
    ⟨_,hf,fun _ hx => (fn.2 _ hx).2,sur⟩))

def FlatGraph (A O S W D : Obj.{u}) :=
  ∀ x ∈ A, ∀ y ∈ S, pairSet x y ∈ D → ∀ n ∈ O, pairSet x n ∈ W ↔ n ∈ y

namespace Bound
variable (l : Bound V C R g e k T S)
include l

theorem flatTest : Test V C g T k (fun v => ∃ t ∈ v 0, ∃ w ∈ t, ∃ d ∈ t,
    (v 0).Equiv (pairSet w d) ∧ FlatGraph (v 1) (v 2) (v 3) w d) :=
  l.someTest 0 4 (l.someTest 4 5 (l.someTest 4 6 (l.andTest (l.pairTest 0 5 6)
    (l.allTest 1 7 (l.allTest 3 8 (l.impTest (l.edgeTest 6 7 8)
      (l.allTest 2 9 (l.iffTest (l.edgeTest 5 7 9) (l.memTest 9 8)))))))))

theorem makeFlat : Test V C g T k (fun v => ∃ x ∈ v 1, ∃ n ∈ v 2,
    (v 0).Equiv (pairSet x n) ∧ ∃ y ∈ v 3, pairSet x y ∈ v 4 ∧ n ∈ y) :=
  l.someTest 1 5 (l.someTest 2 6 (l.andTest (l.pairTest 0 5 6)
    (l.someTest 3 7 (l.andTest (l.edgeTest 4 5 7) (l.memTest 6 7)))))

end Bound

theorem Producer.flatten (p : Producer V C R g e k) (ha : A ∈ byNames V C g)
    (ho : O ∈ byNames V C g) (hs : S ∈ byNames V C g) (hd : D ∈ byNames V C g)
    (fn : SetFunction A S D) (ht : T ∈ byNames V C g) (prod : Cartesian A O T) :
    ∃ W ∈ byNames V C g, W ⊆ T ∧ FlatGraph A O S W D := by
  obtain ⟨W,hw,r⟩ := p.context.select ht ha ho hs hd _ (fun L => L.makeFlat)
  refine ⟨_,hw,PSet.subset_iff.mpr fun _ h => ((r _).mp h).1,fun x hx y hy e' n hn => ?_⟩
  constructor
  · intro h
    obtain ⟨_,_,_,_,E,z,hz,t,v⟩ := ((r _).mp h).2
    obtain ⟨ex,en⟩ := groundPair_inj E
    have ey := (fn.2 _ hx).2 _ hz _ hy
      ((PSet.Mem.congr_left (pairSet_congr ex (.refl _))).mpr t) e'
    exact (PSet.Mem.congr_right ey).mp ((PSet.Mem.congr_left en).mpr v)
  · exact fun h => (r _).mpr ⟨(prod _).mpr ⟨_,hx,_,hn,.refl _⟩,_,hx,_,hn,.refl _,_,hy,e',h⟩

end IU1794.Extension.Internal.Ordinary.Total
end
