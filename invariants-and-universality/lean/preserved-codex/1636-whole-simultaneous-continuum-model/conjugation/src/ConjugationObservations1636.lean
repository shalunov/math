import ConjugationControl1636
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
namespace Conjugation
open Multiplication Language
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

namespace Source
variable {G : GroupCode V} (s : Source G)

def obs (i k t : V.obj) := s.pLine.val i t * s.wLine.val k t * s.nLine.val i t

theorem first_obs (i k t : V.obj) :
    s.obs i k t * s.pLine.val i t = s.pLine.val i t * s.wLine.val k t := by
  unfold obs
  rw [Line.role_at s.active s.pivot,Line.role_at s.active s.pivot⁻¹]
  split <;> simp [mul_assoc]

theorem second_obs (hk : V.mem k V.omegaTwo) (jk : V.mem j k) (ij : V.mem i j)
    (u : Uniform V s.F i j k) (t : V.obj) :
    s.obs i k t * s.qLine.val j t = s.qLine.val j t * s.wLine.val k t := by
  unfold obs
  rw [Line.role_at,Line.role_at,Line.role_at,Line.role_at]
  by_cases h : (Multiplication.top V).bit k t
  · have l : s.active.bit i t ↔ s.active.bit j t := by
      change k = π₀ V t at h
      subst k
      exact (ends hk jk ij u).2 _
    simp only [l,h,ite_true]
    split
    · exact s.atQ
    simp
  simp only [h,ite_false]
  split <;> simp

theorem last_obs (hk : V.mem k V.omegaTwo) (jk : V.mem j k) (ij : V.mem i j)
    (u : Uniform V s.F i j k) :
    ∃ t, V.mem t (grid V) ∧ s.obs i k t * s.rLine.val j t ≠ s.rLine.val j t * s.wLine.val k t := by
  have hi := (inf_two V).1.1.1 _ ((inf_two V).1.1.1 _ hk _ jk) _ ij
  refine ⟨_,pair_mem hk hi,?_⟩
  have v := ends hk jk ij u
  have a : s.active.bit i (V.ordered k i) := by
    simpa only [active,Multiplication.active,π₀_pair,π₁_pair] using v.1
  have b : s.active.bit j (V.ordered k i) := by
    simpa only [active,Multiplication.active,π₀_pair,π₁_pair] using (v.2 _).mp v.1
  have c : (Multiplication.top V).bit k (V.ordered k i) := (π₀_pair V k i).symm
  unfold obs
  rw [Line.role_at,Line.role_at,Line.role_at,Line.role_at]
  simpa only [a,b,c,ite_true] using s.marked_ne

end Source
end Conjugation
end Interval
end IU1636.Relative
