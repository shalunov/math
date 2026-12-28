import ConjugationObservations1636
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

variable {G : GroupCode V}

theorem finitely_many (l : List (Line G)) :
    ∃ A, (∀ r ∈ l, ∀ i, V.mem i V.omegaTwo → V.mem (r.row i) A) ∧
      (∀ x, V.mem x A → V.Map x (grid V) G.carrier) ∧ V.AtMost A V.omegaTwo := by
  induction l with
  | nil =>
    refine ⟨V.empty,by simp,fun _ p => (V.laws.empty_spec _ p).elim,?_⟩
    exact sub_bound (fun _ p => (V.laws.empty_spec _ p).elim)
  | cons r rs ih =>
    obtain ⟨B,m,g,b⟩ := ih
    obtain ⟨A,h,t⟩ := image_family r.rowDF V.omegaTwo
    refine ⟨join V A B,?_,?_,join_bound (inf_two V) t b⟩
    · intro w e i hi
      rw [join_iff]
      rcases List.mem_cons.mp e with rfl|p
      · exact .inl ((h _).mpr ⟨i,hi,rfl⟩)
      exact .inr (m _ p _ hi)
    intro x hx
    rcases (join_iff V _ _ _).mp hx with f|p
    · obtain ⟨i,_,rfl⟩ := (h _).mp f
      exact r.map i
    exact g x p

theorem generate (l : List (Line G)) :
    ∃ Y, V.AtMost Y V.omegaTwo ∧ Part G Y ∧
      ∀ r ∈ l, ∀ i, V.mem i V.omegaTwo → V.mem (r.row i) Y := by
  obtain ⟨A,h,t,u⟩ := finitely_many (Line.const 1 :: l)
  obtain ⟨Y,v,w,b,c⟩ := Expansion.generate_power (ternary G) (closed G) (bit_bound (inf_two V)) t u
  have e : V.mem ((Line.const (1 : Point G)).row V.empty) Y :=
    v _ (h _ (List.mem_cons_self ..) _ (zero_two V))
  exact ⟨Y,b,⟨w,e,c⟩,fun r hr i hi => v _ (h r (List.mem_cons_of_mem _ hr) i hi)⟩

namespace Source
variable (s : Source G)
structure Has (Y : V.obj) : Prop where
  p : ∀ i, V.mem i V.omegaTwo → V.mem (s.pLine.row i) Y
  n : ∀ i, V.mem i V.omegaTwo → V.mem (s.nLine.row i) Y
  q : ∀ i, V.mem i V.omegaTwo → V.mem (s.qLine.row i) Y
  r : ∀ i, V.mem i V.omegaTwo → V.mem (s.rLine.row i) Y
  w : ∀ i, V.mem i V.omegaTwo → V.mem (s.wLine.row i) Y
  d : ∀ i, V.mem i V.omegaTwo → V.mem (s.dLine.row i) Y

theorem part : ∃ Y, V.AtMost Y V.omegaTwo ∧ Part G Y ∧ s.Has Y := by
  obtain ⟨Y,m,g,h⟩ := generate [s.pLine,s.nLine,s.qLine,s.rLine,s.wLine,s.dLine]
  exact ⟨Y,m,g,h _ (by simp),h _ (by simp),h _ (by simp),h _ (by simp),h _ (by simp),h _ (by simp)⟩
end Source

end Conjugation
end Interval
end IU1636.Relative
