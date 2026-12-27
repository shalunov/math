import IU631Model
import IU631Strategy
open IU16410 IU823FO
open IU823 (U TransitiveZF RealM om)
open IU1082 (nat real)
open IU631 (C Q K X Tag QuotM q)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631FO
universe u
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
namespace Iso
variable (I : Iso M Z)
open Alternating
variable {p q : Fn M}


def index (i : N M) := (I.standard i).choose
theorem liftIndex (i : N M) : liftN (I.index i) = i := (I.standard i).choose_spec
theorem indexOut (i : N M) : I.out i.v = nat (I.index i) := by
  rw [← I.lift,I.liftIndex]

theorem evenLift (i : ℕ) : liftN (M:=M) (i+i) = ev (liftN i) := by
  induction i with
  | zero => exact ev0.symm
  | succ i ih =>
    rw [show i+1+(i+1) = i+i+1+1 by omega,liftN,liftN,liftN,evS,ih]

def streamOf (p : Fn M) (n : ℕ) := I.index (p (liftN n))

theorem seq (h : Inside p) : I.out (graphOf p) = IU823.seqCode (I.streamOf p) := by
  ext t
  rw [IU823.seqCode,IU1082.graph,ZFSet.mem_range]
  constructor
  · intro a
    obtain ⟨u,rfl,hu⟩ := I.onto a
    obtain ⟨i,rfl⟩ := (h.graph _).mp hu
    obtain ⟨n,rfl⟩ := I.standard i
    exact ⟨n,by rw [I.ordered,I.lift,I.indexOut]; rfl⟩
  · rintro ⟨n,rfl⟩
    rw [streamOf,← I.indexOut,← I.lift,← I.ordered,← I.elem]
    exact (h.graph _).mpr ⟨_,rfl⟩

include I in
theorem liftLt (n m : ℕ) : liftN (M:=M) n < liftN m ↔ n < m := by
  rw [← IU823.nat_mem,← I.lift,← I.lift,← I.elem]
  rfl

theorem headerOut {n : ℕ} {a : M.obj} (e : Header p q (liftN n) a) :
    I.out a = IU823.hist (fun j : Fin n => I.streamOf (moves p q) j.val) := by
  ext t
  rw [IU823.hist,ZFSet.mem_range]
  constructor
  · intro a
    obtain ⟨u,rfl,hu⟩ := I.onto a
    obtain ⟨i,hi,rfl⟩ := (e _).mp hu
    obtain ⟨m,rfl⟩ := I.standard i
    exact ⟨⟨m,(I.liftLt _ _).mp hi⟩,by rw [I.ordered,I.lift,I.indexOut]; rfl⟩
  · rintro ⟨j,rfl⟩
    rw [streamOf,← I.indexOut,← I.lift,← I.ordered,← I.elem]
    exact (e _).mpr ⟨_,(I.liftLt _ _).mpr j.isLt,rfl⟩

def player (first : Bool) := if first then 0 else 1

theorem whenTurn {first : Bool} (n : ℕ) (h : n % 2 = player first) :
    ∃ i, len first i = liftN (M:=M) n := by
  cases first
  · refine ⟨liftN (n/2),?_⟩
    have l : n % 2 = 1 := h
    have a : n = n/2 + n/2 + 1 := by omega
    conv => rhs; rw [a,liftN,evenLift]
    rfl
  · refine ⟨liftN (n/2),?_⟩
    have l : n % 2 = 0 := h
    have a : n = n/2 + n/2 := by omega
    conv => rhs; rw [a,evenLift]
    rfl

theorem moveAct {first : Bool} {n : ℕ} {i : N M} (h : Inside p) (g : Inside q)
    (e : len first i = liftN n) {s : U} (hs : s ∈ L) (t : N M) :
    Act first (I.inn hs) (keyOf first p q i) t ↔
      ZFSet.pair (IU823.hist (fun j : Fin n => I.streamOf (moves p q) j.val))
        (nat (I.index t)) ∈ s := by
  obtain ⟨a,ha⟩ := headerIn h g (len first i)
  rw [actIff h g ha,I.elem,I.ordered,I.back,I.indexOut]
  rw [e] at ha
  rw [I.headerOut ha]

end Iso
end IU631FO
