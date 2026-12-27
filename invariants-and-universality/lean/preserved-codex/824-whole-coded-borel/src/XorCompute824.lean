import AlgLeast824
import XorOpen824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {C Q V S T p f W E d q : M.obj}

open Run
variable {x y z D B n l : M.obj} {q' : Program M} {k i j t : Nat}
include h
theorem test_offset (a : machineLine q' k 2 1 i j)
    (u : reached q' B n (number M k) M.empty l)
    (e : (M.app B l = M.one ∧ t = i) ∨ (M.app B l = M.empty ∧ t = j)) :
    reached q' B n (number M t) M.empty l := by
  obtain ⟨v,p,m,f,g,d⟩ := u
  refine ⟨v,flight_more h p a.1 (number_nat h t) m ?_,m,f,g,d⟩
  refine ⟨fun _ _ _ => rfl,.inr (.inr ⟨by rw [a.2.1]; exact h.no_loop _,rfl,?_⟩)⟩
  rw [a.2.2.1,show number M 1 = M.one from rfl,g,a.2.2.2.1,a.2.2.2.2]
  exact e.imp (fun ⟨b,c⟩ => ⟨b,congrArg (number M) c⟩) (fun ⟨b,c⟩ => ⟨b,congrArg (number M) c⟩)

theorem raised_bit (a : machineLine q' k 0 0 i j)
    (u : reached q' B n (number M k) M.empty l) :
    reached q' B n (number M i) M.one l := by
  obtain ⟨v,p,m,f,g,d⟩ := u
  have no := h.succ_nat h.zero_nat
  obtain ⟨W,mw,b,e⟩ := change_reg h m h.zero_nat no
  refine ⟨W,flight_more h p a.1 (number_nat h i) mw ?_,mw,e,
    (b _ no h.zero_ne_one.symm).trans g,fun s ns w o => (b s ns w).trans (d s ns w o)⟩
  refine ⟨?_,.inl ⟨a.2.1,a.2.2.2.1.symm,?_⟩⟩
  · rw [a.2.2.1]
    exact b
  · rw [a.2.2.1]
    exact e.trans (congrArg M.succ f.symm)

/-- The machine assembles the pair of addresses before either oracle query. -/
theorem xor_compute (d : affine M true D) (w : weave M D x y B)
    (rz : real M z) (u : xorAt M y M.omega x z) : tle M z B := by
  let op : Nat → Nat := fun i => match i with | 0 => 1 | 3 | 6 | 7 => 2 | _ => 0
  let reg : Nat → Nat := fun i => match i with | 0 | 8 => 0 | _ => 1
  let yes : Nat → Nat := fun i => match i with
    | 0 => 3 | 1 => 2 | 2 => 0 | 3 => 5 | 4 => 6 | 5 => 7 | 6 => 8 | _ => 9
  let no : Nat → Nat := fun i => match i with | 0 => 1 | 3 => 4 | 6 => 9 | _ => 8
  obtain ⟨p,lp,exit,g⟩ := fixed_program h op reg yes no 9
  refine ⟨_,_,_,_,_,lp.1,lp.2.1,lp.2.2.1,lp.2.2.2.1,lp.2.2.2.2,?_⟩
  intro n nn
  obtain ⟨J,m,a⟩ := affine_step h true
  have o : orbit M D J := ⟨d.1,d.2.1,fun i ni => (d.2.2 i ni).trans (a _ (d.1.2 _ ni).1).symm⟩
  have start : reached p B n M.empty M.empty (M.app D n) := by
    refine consume h lp w.1 m o nn ?_
    intro s b ns nb v
    rw [a _ nb]
    exact read_inc h (g 2 (by decide)) (read_inc h (g 1 (by decide)) (read_take h (g 0 (by decide)) ns v))
  have e := u _ nn
  rw [w.2.1 _ nn,w.2.2 _ nn] at e
  have r := read_dec h (g 0 (by decide)) start
  have l := (d.1.2 _ nn).1
  have o' := (w.1.2 _ (h.succ_nat l)).1
  have nz := h.zero_ne_one
  rcases h.bool_choice (w.1.2 _ l).1 with b|b
  · have eq := h.bit_present (rz.2 _ nn).1 o' (by rw [e,b]; simp [nz])
    exact read_bit h (g 6 (by decide)) (g 8 (by decide)) w.1
      (read_inc h (g 4 (by decide)) (test_offset h (g 3 (by decide)) r (.inr ⟨b,rfl⟩))) exit eq
  have s := read_inc h (g 5 (by decide)) (test_offset (t:=5) h (g 3 (by decide)) r (.inl ⟨b,rfl⟩))
  rcases h.bool_choice o' with a'|a'
  · have v : M.app z n = M.one := e.mpr (by simp [b,a',nz])
    have t := raised_bit h (g 8 (by decide)) (test_offset h (g 7 (by decide)) s (.inr ⟨a',rfl⟩))
    rw [← v] at t
    exact landed t exit
  have v : M.app z n = M.empty := h.bit_present (rz.2 _ nn).1
    ((h.succ_iff ..).mpr (.inr ((h.succ_iff ..).mpr (.inl rfl)))) (by simp [e,b,a',nz])
  have t := test_offset (t:=9) h (g 7 (by decide)) s (.inl ⟨a',rfl⟩)
  exact landed (x:=z) (n:=n) (q:=p) (i:=number M 9) (b:=M.succ (M.app D n)) (by rw [v]; exact t) exit
end Brief824.Degree
