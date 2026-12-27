import BoundedTests1794

/-! The exact Kuratowski-pair graph predicate, including absence of
extraneous edges and uniqueness of values up to set equality. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
variable {T S : Obj.{u}}

theorem double_iff (x a b : Obj.{u}) : x.Equiv {a,b} ↔
    a ∈ x ∧ b ∈ x ∧ ∀ z ∈ x, z.Equiv a ∨ z.Equiv b := by
  constructor
  · intro e
    exact ⟨(PSet.Mem.congr_right e).mpr (PSet.mem_pair.mpr (.inl (.refl _))),
      (PSet.Mem.congr_right e).mpr (PSet.mem_pair.mpr (.inr (.refl _))),
      fun _ h => PSet.mem_pair.mp ((PSet.Mem.congr_right e).mp h)⟩
  · rintro ⟨ha,hb,h⟩
    apply PSet.Mem.ext
    intro z
    rw [PSet.mem_pair]
    exact ⟨h z,fun he => he.elim (fun e => (PSet.Mem.congr_left e).mpr ha)
      (fun e => (PSet.Mem.congr_left e).mpr hb)⟩

theorem ordered_iff (x a b : Obj.{u}) : x.Equiv (pairSet a b) ↔
    ∃ u ∈ x, ∃ v ∈ x, u.Equiv {a,a} ∧ v.Equiv {a,b} ∧ x.Equiv {u,v} := by
  have one : PSet.Equiv ({a} : Obj.{u}) {a,a} := by
    apply PSet.Mem.ext
    intro z
    rw [PSet.mem_singleton,PSet.mem_pair,or_self]
  constructor
  · intro e
    have h := (double_iff _ _ _).mp e
    exact ⟨_,h.1,_,h.2.1,one,.refl _,e⟩
  · rintro ⟨u,_,v,_,hu,hv,e⟩
    apply e.trans
    apply PSet.Mem.ext
    intro z
    rw [pairSet,PSet.mem_pair,PSet.mem_pair]
    have eu := hu.trans one.symm
    exact or_congr ⟨fun h => h.trans eu,fun h => h.trans eu.symm⟩
      ⟨fun h => h.trans hv,fun h => h.trans hv.symm⟩

namespace Bound
variable (l : Bound V C R g e k T S)
include l

theorem doubleTest (i j m : ℕ) :
    Test V C g T k (fun v => (v i).Equiv {v j,v m}) := by
  let n := j + m + 1
  have hj : j ≠ n := by unfold n; omega
  have hm : m ≠ n := by unfold n; omega
  apply (l.andTest (l.memTest j i) (l.andTest (l.memTest m i)
    (l.allTest i n (l.orTest (l.eqTest n j) (l.eqTest n m))))).congr
  intro v
  simp only [put,ite_eq_left,ite_eq_right hj,ite_eq_right hm,double_iff]

theorem pairTest (i j m : ℕ) :
    Test V C g T k (fun v => (v i).Equiv (pairSet (v j) (v m))) := by
  let n := i + j + m + 1
  have hi : i ≠ n := by unfold n; omega
  have hj : j ≠ n := by unfold n; omega
  have hm : m ≠ n := by unfold n; omega
  have hi' : i ≠ n+1 := by unfold n; omega
  have hj' : j ≠ n+1 := by unfold n; omega
  have hm' : m ≠ n+1 := by unfold n; omega
  have hn : n ≠ n+1 := by omega
  apply (l.someTest i n (l.someTest i (n+1) (l.andTest (l.doubleTest n j j)
    (l.andTest (l.doubleTest (n+1) j m) (l.doubleTest i n (n+1)))))).congr
  intro v
  simp only [put,ite_eq_left,ite_eq_right hi,ite_eq_right hj,ite_eq_right hm,
    ite_eq_right hi',ite_eq_right hj',ite_eq_right hm',ite_eq_right hn,ordered_iff]

theorem edgeTest (i j m : ℕ) :
    Test V C g T k (fun v => pairSet (v j) (v m) ∈ v i) := by
  let n := j + m + 1
  have hj : j ≠ n := by unfold n; omega
  have hm : m ≠ n := by unfold n; omega
  apply (l.someTest i n (l.pairTest n j m)).congr
  intro v
  simp only [put,ite_eq_left,ite_eq_right hj,ite_eq_right hm]
  exact ⟨fun ⟨_,hx,ex⟩ => (PSet.Mem.congr_left ex).mp hx,fun h => ⟨_,h,.refl _⟩⟩

theorem functionTest :
    Test V C g T k (fun v => SetFunction (v 1) (v 2) (v 0)) := by
  have a := l.allTest 0 3 (l.someTest 1 4 (l.someTest 2 5 (l.pairTest 3 4 5)))
  have b := l.someTest 2 4 (l.edgeTest 0 3 4)
  have c := l.allTest 2 4 (l.allTest 2 5 (l.impTest (l.edgeTest 0 3 4)
    (l.impTest (l.edgeTest 0 3 5) (l.eqTest 4 5))))
  exact l.andTest a (l.allTest 1 3 (l.andTest b c))

end Bound
end IU1794.Extension.Internal.Ordinary.Total
end
