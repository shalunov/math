import GlassLights1634
import TailOutcome1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Glass
open Tail (Book)
open Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
open IU1634.Syntax.LMSW (Square)

variable {U I N D E M w u' i' j' : V.obj}
open IU16410 (FiniteSet)
namespace System
variable {s : System V}
open Syntax.LMSW (positive)

theorem positive_ending (a : Base V T) (g : Generic s.order G) (h : o ∈ G) :
    positive (carrier s.code g o) := by
  let E := space g h
  let X := E.power E.omega
  obtain ⟨Z,z⟩ := E.cartesian X X
  obtain ⟨F,b,_,_⟩ := (world s.code g h).interpretation
  obtain ⟨L,l,t⟩ := labels g h (b g)
  obtain ⟨D,d,c,key⟩ := sigma (g.name F) z
  have u : s.pages.Reads s.order g o s.code (axioms g h) Z D := by
    refine ⟨d,L,l,?_⟩
    intro x y hx hy w n hn
    have i : E.mem (inc g o x) E.omegaTwo := (inc_mem s.code g h _ _).mpr hx
    have j : E.mem (inc g o y) E.omegaTwo := (inc_mem s.code g h _ _).mpr hy
    have m : E.mem (inc g o n) E.omega := (inc_mem s.code g h _ _).mpr hn
    refine (key _ _ (ev_mem l i) (ev_mem l j) _ m).trans (Iff.trans ?_ (trace g hx hy w hn))
    have r (k) := windows (x:=x) (y:=y) (n:=n) (m:=k) (U:=E.ev L (inc g o x))
      (W:=E.ev L (inc g o y)) g h (b g) (fun _ e => t _ _ hx e) (fun _ e => t _ _ hy e)
    constructor
    · rintro ⟨m,hm,v⟩
      obtain ⟨k,hk,rfl⟩ := (inc_members g h V.omega _).mp hm
      exact ⟨k,hk,mt (r _).mpr v⟩
    rintro ⟨k,hk,v⟩
    exact ⟨inc g o k,(inc_mem s.code g h _ _).mpr hk,mt (r _).mp v⟩
  obtain ⟨ar,sq⟩ := Tail.Book.outcome a s.code s.chain
    (fun _ j => (s.records _).mpr j.1) s.coded_size.2 g h (axioms g h) z u
  exact ⟨ar,X,Z,D,rfl,z,sq,c⟩

def Ending (V : ZFCModel.{0}) :=
  ∃ s : System V, ∃ G, ∃ g : Generic s.order G,
    World s.code g (blank V) ∧ Preserves s.code g (blank V) ∧
    (carrier s.code g (blank V)).ZFC ∧ positive (carrier s.code g (blank V))

theorem ending (a : Base V T) : Ending V := by
  obtain ⟨s⟩ := setup a
  obtain ⟨G,⟨g⟩,h⟩ := generic a.1 s.high
  exact ⟨_,_,g,world _ _ h,ccc_preserves _ _ h s.chain,axioms g h,positive_ending a g h⟩

theorem con_positive (h : Syntax.Con Syntax.ordinary) :
    Syntax.Con (Syntax.withSentence Syntax.positiveCode.test) := by
  obtain ⟨_,_,a⟩ := ordinary_base h
  obtain ⟨s,_,g,_,_,z,v⟩ := ending a
  exact (Syntax.con_sentence Syntax.positiveCode).mpr ⟨model _ _ _ z,v⟩
end System
end Glass
end
end IU1634.Native
