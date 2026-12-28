import BalanceTrace1636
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
namespace Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

theorem found (h : i ≠ V.empty) : ∃ j, V.mem j i := by
  by_contra e
  exact h (V.laws.ext _ _ (fun x => ⟨fun a => (e ⟨_,a⟩).elim,fun a => (V.laws.empty_spec _ a).elim⟩))

theorem choiceG {X : Type} {C : V.Ctx X} {P : X → Prop} [inst : ∀ z, Decidable (P z)]
    {x y : X → Point G} (d : DP (bindC C) (fun z => P z.1)) (u : DG C x) (v : DG C y) :
    DG C (fun z => if P z then x z else y z) := by
  unfold DG
  simp only [apply_ite Point.v]
  exact branch d u v

variable {C : Point G → Prop}
abbrev spike (a : V.obj) (p : Point G) (i : V.obj) := if a = i then p else 1

theorem Sum.congr (h : Sum C α p') (e : ∀ i, V.mem i V.omegaTwo → α i = β i) :
    Sum C β p' := by
  obtain ⟨S,s,g,t⟩ := h
  refine ⟨S,s,g,fun i hi => ⟨(t i hi).1,fun l => ?_⟩⟩
  obtain ⟨r,h,p⟩ := (t i hi).2 l
  refine ⟨r,h,fun j k m => ?_⟩
  dsimp only
  rw [←e _ (prior hi k)]
  exact p _ k m

theorem single (ha : V.mem a V.omegaTwo) (u : C 1) (p : C p') : Sum C (spike a p') p' := by
  let w := fun i => if V.mem a i then p' else 1
  have d : DG (singleC V) w := choiceG (DP.mem (DF.const _ a) (DF.input V).up)
    (DG.const _ _) (DG.const _ _)
  apply certify d
  refine ⟨ite_eq_right (V.laws.empty_spec _),ite_eq_left ha,?_⟩
  intro i hi
  constructor
  · unfold w; split <;> assumption
  intro ne
  have o := ord_mem (cut V) hi
  by_cases h : V.mem a i
  · refine ⟨_,h,fun j k m => ?_⟩
    dsimp only [w,spike]
    rw [ite_eq_left h]
    rcases o.2.2 _ _ h k with rfl|q|q
    · rw [ite_eq_right (IU16410.not_self V _),ite_eq_left rfl,one_mul]
    · rw [ite_eq_left q,ite_eq_right (show a ≠ j from fun e => IU16410.not_self V j (e ▸ q)),mul_one]
    exact (m q).elim
  obtain ⟨r,l⟩ := found ne
  refine ⟨_,l,fun j k _ => ?_⟩
  dsimp only [w,spike]
  rw [ite_eq_right h,ite_eq_right (show ¬V.mem a j from fun t => h (o.1 _ k _ t)),
    ite_eq_right (show a ≠ j from fun e => h (e.symm ▸ k)),mul_one]

theorem quiet (u : C 1) : Sum C (fun _ => 1) 1 := by
  apply (single (zero_two V) u u).congr
  intro i _
  simp [spike]

end Balance
end Interval
end IU1636.Relative
