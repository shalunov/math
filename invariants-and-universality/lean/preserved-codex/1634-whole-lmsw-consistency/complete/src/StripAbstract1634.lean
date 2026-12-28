import StripGrid1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Strip
open Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
open IU1634.Syntax.LMSW (Square)

variable {U I N D E M w i' j' : V.obj}
open Glass.System (assemble)
namespace Grid
variable {s : Grid V}

theorem abstract_square (a : Base V T) (g : Generic s.order G) (h : o ∈ G)
    {Z : g.Domain} (z : (space g h).Product ((space g h).power (space g h).omega)
      ((space g h).power (space g h).omega) Z) :
    Syntax.LMSW.Arithmetic (carrier s.code g o) ∧
    ∃ D, Square (space g h).toSets ((space g h).power (space g h).omega) Z D := by
  let E := space g h
  obtain ⟨D⟩ := Tail.book a s.small
  obtain ⟨L,K,m,j⟩ := inverse (V:=E) (inject g h)
  obtain ⟨F,b,_,_⟩ := (world s.code g h).interpretation
  obtain ⟨Y,y₀⟩ := V.cartesian V.omega s.C
  obtain ⟨J,r⟩ := V.defineRel V.omegaTwo Y
    (fun i t => V.mem t (V.ev D.J i)) (by cells1634)
  let R (t n : E.obj) := ∃ p, E.mem p (g.name F) ∧ E.atPair (inc g o J)
    (val2 E (inc g o D.F) (E.ev K (π₀ E t)) (E.ev K (π₁ E t))) (E.ordered n p)
  obtain ⟨H,w,u⟩ := assemble E Z (R:=R) (by unfold R; cells1634)
  have read : D.Reads s.order g o s.code (axioms g h) Z H := by
    refine ⟨w,L,m,?_⟩
    intro x y hx hy _ n hn
    have i : E.mem (inc g o x) E.omegaTwo := (inc_mem s.code g h _ _).mpr hx
    have k : E.mem (inc g o y) E.omegaTwo := (inc_mem s.code g h _ _).mpr hy
    have l : E.mem (inc g o n) E.omega := (inc_mem s.code g h _ _).mpr hn
    refine (u _ (pair_of z (ev_mem m i) (ev_mem m k)) _ l).trans ?_
    simp only [R,π₀_pair,π₁_pair,j _ i,j _ k]
    have e : val2 E (inc g o D.F) (inc g o x) (inc g o y) = inc g o (val2 V D.F x y) := by
      unfold val2
      rw [←inc_ordered s.code g h]
      exact Tail.checked_ev s.code g h (axioms g h) D.good.1 (pair_of D.prod hx hy)
    rw [e]
    have value (q) (hq : q ∈ G) : E.atPair (inc g o J) (inc g o (val2 V D.F x y))
        (E.ordered (inc g o n) (inc g o q)) ↔ V.atPair (D.sheet x y) n q := by
      rw [←inc_ordered s.code g h]
      exact (inc_entry s.code g h _ _ _).trans (r.2 _ _ (ev_mem D.good.1 (pair_of D.prod hx hy))
        (pair_of y₀ hn ((s.cond _).mpr (g.valid _ hq))))
    constructor
    · rintro ⟨p,hp,t⟩
      obtain ⟨q,hq,rfl⟩ := (b g _).mp hp
      exact ⟨_,hq,(value _ hq).mp t⟩
    rintro ⟨p,hp,t⟩
    exact ⟨_,(b g _).mpr ⟨p,hp,rfl⟩,(value _ hp).mpr t⟩
  have d := Tail.Book.outcome a s.code s.chain (fun _ t => (s.cond _).mpr t)
    ⟨_,s.cond,s.small⟩ g h (axioms g h) z read
  exact ⟨d.1,_,d.2⟩

end Grid
end Strip
end
end IU1634.Native
