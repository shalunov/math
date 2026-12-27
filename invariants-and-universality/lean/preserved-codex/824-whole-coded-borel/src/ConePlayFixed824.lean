import ConePlayTable824
import ConesRelative824
import TransLast824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000
set_option maxRecDepth 5500
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
noncomputable section
namespace Brief824.Degree
open Relative Run
universe u
variable {M : Model.{u}} (h : ZF M.toSets)
include h in
theorem opponent_equiv
    (side : Bool) {s : Fn M} (hs : Inside s) :
    ∃ t, real M.toSets t ∧ ∀ x, real M.toSets x → tle M.toSets t x →
      ∃ p : Plays M, IU8111DC.follows (side = true) s p ∧
        equivalent M.toSets x (binary (combined p)) := by
  obtain ⟨y,d⟩ := ConeMachine.strategy_table h side hs
  refine ⟨binary y,bit_graph_real h y,?_⟩
  intro x rx v
  let a := streamReal M x
  have g : binary a = x := graph_streamReal h rx
  rw [← g] at v ⊢
  obtain ⟨D,l,w⟩ := binary_weave h y a
  have e := weave_least h l w (bit_graph_real h a) v (tle_refl h (bit_graph_real h a))
  exact ⟨opponentRun side hs a,opponentRun_follows side hs a,ConeMachine.sufficient h side hs
    (tle_trans h (bit_graph_real h _) w.1 (bit_graph_real h _) (d a) e)⟩

section
variable {A B : Sets.{u}} (j : Inner A B) (z : choice A)
variable {q p r : A.obj}

theorem across_equiv (a : ZF A) {x y : A.obj} (rx : real A x) (ry : real A y)
    (e : equivalent A x y) (v : across A p x r) : across A p y r :=
  fun _ rz t => v _ rz ⟨tle_trans a rx ry rz e.1 t.1,tle_trans a rz ry rx t.2 e.2⟩

include z in
theorem fixed_signed (a : ZF A) (cq : Brief824.code A q) (rr : real A r) :
    ∃ side : Bool, cone A (fun x => ∃ y, real A y ∧ equivalent A x y ∧
      (I A q y r ↔ side = true)) := by
  obtain ⟨side,s,hs,e⟩ := fixed_parameter (M:=modelOf a) a z cq rr
  obtain ⟨b,rb,u⟩ := opponent_equiv (M:=modelOf a) a side hs
  refine ⟨side,b,rb,?_⟩
  intro x rx v
  obtain ⟨p,f,t⟩ := u _ rx v
  exact ⟨_,bit_graph_real (M:=modelOf a) a _,t,e p f⟩

include z in
theorem across_signed (a : ZF A) (cq : Brief824.code A q) (c : absoluteness A p q) (rr : real A r) :
    ∃ side : Bool, cone A (fun x => across A p x r ↔ side = true) := by
  obtain ⟨side,b,rb,v⟩ := fixed_signed z a cq rr
  refine ⟨side,b,rb,?_⟩
  intro x rx t
  obtain ⟨y,ry,e,d⟩ := v _ rx t
  have k : across A p x r ↔ across A p y r :=
    ⟨across_equiv a rx ry e,across_equiv a ry rx ⟨e.2,e.1⟩⟩
  exact k.trans ((c (same a) ry rr).symm.trans d)

include z in
theorem across_positive (a : ZF A) (cq : Brief824.code A q) (c : absoluteness A p q) (rr : real A r)
    (f : cofinalReal A (fun x => across A p x r)) :
    cone A (fun x => across A p x r) := by
  obtain ⟨side,b,rb,s⟩ := across_signed z a cq c rr
  obtain ⟨x,rx,t,e⟩ := f b rb
  exact ⟨b,rb,fun y ry v => (s y ry v).mpr ((s x rx t).mp e)⟩

include z in
theorem inner_positive (cq : Brief824.code A q) (c : absoluteness A p q) (rr : real A r)
    (f : cone B (fun x => I B (j.i p) x (j.i r))) :
    cone A (fun x => I A q x r ∧ across A p x r ∧ I A p x r) := by
  obtain ⟨b,rb,d⟩ := across_positive z j.inside cq c rr (inner_across_cofinal j cq c rr f)
  exact ⟨b,rb,fun y ry v => ⟨(c (same j.inside) ry rr).mpr (d y ry v),d y ry v,
    across_self j.inside ry (d y ry v)⟩⟩
end
end Brief824.Degree
