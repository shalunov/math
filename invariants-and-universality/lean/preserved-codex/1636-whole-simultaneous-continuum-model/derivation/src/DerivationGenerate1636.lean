import DerivationPower1636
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

namespace Source
variable {R' : Ring V} (s : Source R')

structure Has (Y : V.obj) : Prop where
  p : ∀ i, V.mem i V.omegaTwo → V.mem (s.pLine.row i) Y
  q : ∀ i, V.mem i V.omegaTwo → V.mem (s.qLine.row i) Y
  r : ∀ i, V.mem i V.omegaTwo → V.mem (s.rLine.row i) Y
  w : ∀ i, V.mem i V.omegaTwo → V.mem (s.wLine.row i) Y
  d : ∀ i, V.mem i V.omegaTwo → V.mem (s.dLine.row i) Y

theorem part (a : Scaled R' K A B e L E μ) (b : V.AtMost K V.omegaTwo)
    (g : Field V.toSets K A B z e) :
    ∃ Y d ν, V.AtMost Y V.omegaTwo ∧ Across R' Y d ν ∧ s.Has Y ∧
    ∃ P J N H, Model V.toSets K A B e L E Y P d J N H ∧ Represents V Y N (ν V.empty) := by
  obtain ⟨C,h,v,t⟩ := Conjugation.finitely_many [Conjugation.Line.const 1,s.pLine,s.qLine,s.rLine,s.wLine,s.dLine]
  obtain ⟨Y,l,m,p,w⟩ := generate_power a.df a.closed (alphabet_low a.alphabet b) v t
  have j := l _ (h _ (List.mem_cons_self ..) _ (zero_two V))
  have f := a.subpower g m j w
  have r : s.Has Y := by
    constructor <;> intro i hi <;> exact l _ (h _ (by simp) _ hi)
  exact ⟨Y,_,_,p,f.1,r,f.2⟩

variable {s : Source R'}

theorem first_eq (c : Across R' Y d ν) (h : s.Has Y) (hi : V.mem i V.omegaTwo)
    (hj : V.mem j V.omegaTwo) (ij : V.mem i j) (f : ¬V.atPair s.F i j) :
    ν V.empty (s.dLine.row j) (s.pLine.row i) = d := by
  have a := h.d _ hj
  have b := h.p _ hi
  apply c.ext (c.mul a b) c.zero
  intro t u
  rw [c.atMul u a b,c.atZero u,line_value _ _ u,line_value _ _ u]
  exact s.first_task ij f t

theorem second_eq (c : Across R' Y d ν) (h : s.Has Y) (hi : V.mem i V.omegaTwo)
    (hj : V.mem j V.omegaTwo) (ij : V.mem i j) (f : V.atPair s.F i j) :
    ν V.empty (s.dLine.row i) (s.qLine.row j) = s.rLine.row j ∧
    ν V.empty (s.dLine.row i) (s.wLine.row j) = d := by
  have a := h.d _ hi
  have b := h.q _ hj
  have p := h.w _ hj
  constructor
  · apply c.ext (c.mul a b) (h.r _ hj)
    intro t u
    rw [c.atMul u a b,line_value _ _ u,line_value _ _ u,line_value _ _ u]
    exact s.second_task ij f t
  apply c.ext (c.mul a p) c.zero
  intro t u
  rw [c.atMul u a p,c.atZero u,line_value _ _ u,line_value _ _ u]
  exact s.third_task hj ij f t

theorem observe (c : Across R' Y d ν) (h : s.Has Y) (hk : V.mem k V.omegaTwo)
    (jk : V.mem j k) (ij : V.mem i j) (u : Uniform V s.F i j k) :
    ν V.empty (s.pLine.row i) (s.wLine.row k) = ν V.empty (s.qLine.row j) (s.wLine.row k) ∧
    ν V.empty (s.rLine.row j) (s.wLine.row k) ≠ d := by
  have hj := (inf_two V).1.1.1 _ hk _ jk
  have hi := (inf_two V).1.1.1 _ hj _ ij
  have p := h.p _ hi
  have w := h.w _ hk
  have q := h.q _ hj
  have r := h.r _ hj
  constructor
  · apply c.ext (c.mul p w) (c.mul q w)
    intro t v
    rw [c.atMul v p w,c.atMul v q w,line_value _ _ v,line_value _ _ v,line_value _ _ v]
    exact s.same hk jk ij u t
  intro e
  obtain ⟨t,v,z⟩ := s.different hk jk ij u
  have l := congrArg (values R' t) e
  rw [c.atMul v r w,c.atZero v,line_value _ _ v,line_value _ _ v] at l
  exact z l

end Source
end Derivation
end Interval
end IU1636.Relative
