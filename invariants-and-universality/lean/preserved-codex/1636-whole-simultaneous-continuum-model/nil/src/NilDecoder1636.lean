import NilClassification1636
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
namespace Nil
open Multiplication Language
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

open Palette (val2)

def swap (V : ZFCModel.{0}) (a x : V.obj) :=
  if x = a then V.empty else if x = V.empty then a else x

theorem swap_invol (V : ZFCModel.{0}) (a x : V.obj) : swap V a (swap V a x) = x := by
  by_cases e : x = a
  · subst x
    by_cases h : V.empty = a
    · subst a
      simp [swap]
    simp [swap,h]
  by_cases h : x = V.empty
  · subst x
    simp [swap,e]
  simp [swap,e,h]

theorem point (b : V.AtMost X V.omegaTwo) (h : V.mem o X) :
    ∃ I, V.Map I X V.omegaTwo ∧ V.InjOn I X ∧ V.ev I o = V.empty := by
  obtain ⟨J,j,n⟩ := b
  let a := V.ev J o
  obtain ⟨I,m,t⟩ := V.func X V.omegaTwo (fun x => swap V a (V.ev J x)) (by
    unfold swap
    apply branch (by cells1634) (DF.const _ _)
    apply branch (by cells1634) (DF.const _ _) (by cells1634)) (by
    intro x hx
    unfold swap
    split
    · exact zero_two V
    split
    · exact ev_mem j h
    exact ev_mem j hx)
  refine ⟨I,m,?_,by rw [t _ h,swap,ite_eq_left (show V.ev J o = a from rfl)]⟩
  intro x y hx hy w
  rw [←ev_map m hx,←ev_map m hy,t _ hx,t _ hy] at w
  exact ev_inj j n hx hy ((swap_invol V a _).symm.trans
    ((congrArg (swap V a) w).trans (swap_invol V a _)))

structure Labeling (V : ZFCModel.{0}) (X o M F I L R : V.obj) : Prop where
  code : V.Map I X V.omegaTwo
  inj : V.InjOn I X
  zero : V.ev I o = V.empty
  left : V.Map L V.omegaTwo V.omegaTwo
  right : V.Map R V.omegaTwo V.omegaTwo
  reads : ∀ x y, V.mem x X → V.mem y X →
    val2 V F (V.ev L (V.ev I x)) (V.ev R (V.ev I y)) = V.ev I (op V M x y)

theorem label (s : V.Product V.omegaTwo V.omegaTwo B) (d : Palette.Universal V B V.omegaTwo F)
    (c : OnSet V X (op V M)) (b : V.AtMost X V.omegaTwo) (h : V.mem o X) :
    ∃ I L R, Labeling V X o M F I L R := by
  obtain ⟨I,m,j,z⟩ := point b h
  obtain ⟨g,q,t⟩ := totalize (R:=fun u v => ∃ x y, V.mem x X ∧ V.mem y X ∧
    u = V.ordered (V.ev I x) (V.ev I y) ∧ v = V.ev I (op V M x y))
    (by unfold op;cells1634) B V.omegaTwo (zero_two V)
  obtain ⟨L,R,l,r,w⟩ := d.2 g q
  refine ⟨I,L,R,m,j,z,l,r,?_⟩
  intro x y hx hy
  have a := ev_mem m hx
  have e := ev_mem m hy
  have p := pair_of s a e
  obtain ⟨i,k,hi,hk,eq,f⟩ := t _ p ⟨_,ev_mem m (c hx hy),x,y,hx,hy,rfl,rfl⟩
  obtain ⟨u,v⟩ := ordered_inj (M:=V) eq
  obtain rfl := ev_inj m j hx hi u
  obtain rfl := ev_inj m j hy hk v
  rw [w _ _ a e,val2,ev_map q p,f]

end Nil
end Interval
end IU1636.Relative
