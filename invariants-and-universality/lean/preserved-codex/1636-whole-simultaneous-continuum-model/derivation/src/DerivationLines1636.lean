import DerivationHorn1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Derivation
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

open Conjugation (Line)
structure Source (R' : Ring V) where
  q : Point R'.G
  w : Point R'.G
  F : V.obj
  bad : R'.br (R'.br w q) w ≠ 1

namespace Source
variable {R' : Ring V} (s : Source R')
abbrev pivot := s.q * s.w
abbrev marked := R'.br s.w s.q
abbrev active := Multiplication.active V s.F
abbrev pLine := Line.role s.active s.pivot
abbrev qLine := Line.role s.active s.q
abbrev rLine := Line.role s.active s.marked
abbrev wLine := Line.role (Multiplication.top V) s.w
abbrev dLine := Line.switch (Line.lower V s.F)
  (Line.switch (Multiplication.free V s.F) (Line.const s.w) (Line.const s.pivot)) (Line.const 1)

theorem control (i t : V.obj) : s.dLine.val i t =
    if (Line.lower V s.F).bit i t then
      (if (Multiplication.free V s.F).bit i t then s.w else s.pivot) else 1 := rfl

theorem first_task (ij : V.mem i j) (f : ¬ V.atPair s.F i j) (t : V.obj) :
    R'.br (s.dLine.val j t) (s.pLine.val i t) = 1 := by
  rw [Line.role_at,s.control]
  by_cases a : s.active.bit i t
  · have e : ¬(Multiplication.free V s.F).bit j t := fun z => z ⟨i,a,ij,f⟩
    rw [ite_eq_left a,ite_eq_right e]
    split
    · exact R'.self _
    exact R'.zeroL _
  rw [ite_eq_right a,R'.zeroR]

theorem second_task (ij : V.mem i j) (f : V.atPair s.F i j) (t : V.obj) :
    R'.br (s.dLine.val i t) (s.qLine.val j t) = s.rLine.val j t := by
  rw [Line.role_at,Line.role_at,s.control]
  by_cases a : s.active.bit j t
  · have e : (Line.lower V s.F).bit i t := ⟨j,a,ij,f⟩
    rw [ite_eq_left a,ite_eq_left a,ite_eq_left e]
    split
    · rfl
    rw [pivot,R'.addL,R'.self,one_mul]
  rw [ite_eq_right a,ite_eq_right a,R'.zeroR]

theorem third_task (hj : V.mem j V.omegaTwo) (ij : V.mem i j) (f : V.atPair s.F i j) (t : V.obj) :
    R'.br (s.dLine.val i t) (s.wLine.val j t) = 1 := by
  rw [Line.role_at,s.control]
  by_cases a : (Multiplication.top V).bit j t
  · rw [ite_eq_left a]
    change j = π₀ V t at a
    subst j
    split
    · rename_i h
      rw [ite_eq_left (show (Multiplication.free V s.F).bit i t from
        fun l => incompatible hj l h ⟨ij,f⟩),R'.self]
    exact R'.zeroL _
  rw [ite_eq_right a,R'.zeroR]

theorem same (hk : V.mem k V.omegaTwo) (jk : V.mem j k) (ij : V.mem i j)
    (u : Uniform V s.F i j k) (t : V.obj) :
    R'.br (s.pLine.val i t) (s.wLine.val k t) = R'.br (s.qLine.val j t) (s.wLine.val k t) := by
  rw [Line.role_at,Line.role_at,Line.role_at]
  by_cases h : (Multiplication.top V).bit k t
  · have l : s.active.bit i t ↔ s.active.bit j t := by
      change k = π₀ V t at h
      subst k
      exact (ends hk jk ij u).2 _
    simp only [l,h,ite_true]
    split
    · rw [pivot,R'.addL,R'.self,mul_one]
    rfl
  rw [ite_eq_right h,R'.zeroR,R'.zeroR]

theorem different (hk : V.mem k V.omegaTwo) (jk : V.mem j k) (ij : V.mem i j)
    (u : Uniform V s.F i j k) :
    ∃ t, V.mem t (grid V) ∧ R'.br (s.rLine.val j t) (s.wLine.val k t) ≠ 1 := by
  have hi := (inf_two V).1.1.1 _ ((inf_two V).1.1.1 _ hk _ jk) _ ij
  refine ⟨_,pair_mem hk hi,?_⟩
  have v := ends hk jk ij u
  have a : s.active.bit j (V.ordered k i) := by
    simpa only [active,Multiplication.active,π₀_pair,π₁_pair] using (v.2 _).mp v.1
  have b : (Multiplication.top V).bit k (V.ordered k i) := (π₀_pair V k i).symm
  rw [Line.role_at,Line.role_at,ite_eq_left a,ite_eq_left b]
  exact s.bad
end Source

end Derivation
end Interval
end IU1636.Relative
