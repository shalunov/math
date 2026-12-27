import IU11122RatioDivision

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
open IU11121.Forcing (Intersection intersection cap_event)
noncomputable section
variable {V : ZFCModel.{0}} {S c η T F B R g f h u v w x y z p q r s t a b m : V.obj}
variable {A D E J K L M H I P Q : N V}

/-- Divide a concrete member by a positive external bound for m.
Multiplication back yields an equivalent fraction in the original cut. -/
theorem division_lift (cx : Cut V.toSets x) (div : CutDivision V m x u)
    (ha : 0 < A) (hd : 0 < D) (hi : 0 < I) (hj : 0 < J)
    (no : ¬ V.mem (frac I J) m) (mem : V.mem (frac A D) x) :
    V.mem (frac (A*J) (D*I)) u := by
  refine (division_frac div (times_pos ha hj) (times_pos hd hi)).mpr
    ⟨I,J,hi,hj,no,?_⟩
  exact (repeated_threshold cx (times_pos (times_pos ha hj) hi)
    (times_pos (times_pos hd hi) hj) ha hd (by ring)).mpr mem

theorem division_empty_iff (cm : Cut V.toSets m) (cx : Cut V.toSets x)
    (div : CutDivision V m x u) : u = V.empty ↔ x = V.empty := by
  constructor
  · intro eq
    by_contra ne
    obtain ⟨q,mem⟩ := inhabited_of_ne (V := V) ne
    obtain ⟨a,d,pa,pd,rfl⟩ := read_pos (cx.2.1 _ mem).1
    obtain ⟨s,ps,no⟩ := cm.1
    obtain ⟨i,j,pi,pj,rfl⟩ := read_pos ps
    exact nonempty_set (M := V) (division_lift cx div pa pd pi pj no mem) eq
  intro eq
  apply empty_bound (V := V)
  intro r mr
  obtain ⟨_,_,t,_,_,_,mem⟩ := (div r).mp mr
  exact (V.laws.empty_spec t (eq ▸ mem)).elim

theorem division_unique (du : CutDivision V m x u) (dv : CutDivision V m x v) : u = v :=
  V.laws.ext _ _ fun r => (du r).trans (dv r).symm

theorem division_cut (cx : Cut V.toSets x)
    (sub : V.sub x m) (div : CutDivision V m x u) : Cut V.toSets u := by
  refine ⟨⟨_,positive N.one_pos N.one_pos,?_⟩,?_,?_⟩
  · intro mem
    obtain ⟨i,j,_,_,no,h⟩ := (division_frac div N.one_pos N.one_pos).mp mem
    rw [one_mul,one_mul] at h
    exact no (sub _ h)
  · intro r mr
    have pr := ((div _).mp mr).1
    refine ⟨pr,?_⟩
    obtain ⟨a,d,pa,pd,rfl⟩ := read_pos pr
    obtain ⟨i,j,pi,pj,no,mem⟩ := (division_frac div pa pd).mp mr
    obtain ⟨_,t,mt,lt⟩ := cx.2.1 _ mem
    obtain ⟨b,l,pb,pl,rfl⟩ := read_pos (cx.2.1 _ mt).1
    refine ⟨_,division_lift cx div pb pl pi pj no mt,
      (frac_lt pd (times_pos pl pi)).mpr ?_⟩
    calc
      _ = a*i*l := by ring
      _ < b*(d*j) := (frac_lt (times_pos pd pj) pl).mp lt
      _ = _ := by ring
  intro q r pq mr lt
  obtain ⟨a,d,pa,pd,rfl⟩ := read_pos pq
  obtain ⟨b,l,pb,pl,rfl⟩ := read_pos ((div _).mp mr).1
  obtain ⟨i,j,pi,pj,no,mem⟩ := (division_frac div pb pl).mp mr
  refine (division_frac div pa pd).mpr ⟨i,j,pi,pj,no,
    cx.2.2 _ _ (positive (times_pos pa pi) (times_pos pd pj)) mem
      ((frac_lt (times_pos pd pj) (times_pos pl pj)).mpr ?_)⟩
  calc
    _ = a*l*(i*j) := by ring
    _ < b*d*(i*j) := times_lt ((frac_lt pd pl).mp lt) (times_pos pi pj)
    _ = _ := by ring

end
end IU11122
