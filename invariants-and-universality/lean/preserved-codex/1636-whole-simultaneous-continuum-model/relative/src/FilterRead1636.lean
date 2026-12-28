import GlassLights1634
import ThirdPowers1636
import ClubGuess1636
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

open Glass.System Palette
open Syntax.LMSW (Sigma Square)

variable {s : Glass.System V}
def Displays (V : ZFCModel.{0}) :=
  let X := V.power V.omega
  ∃ Z D, V.Product X X Z ∧ Square V.toSets X Z D ∧ Sigma V.toSets X Z D

def Adec (V : ZFCModel.{0}) :=
  V.CountablePower V.omegaTwo ∧ ∃ B F, V.Product V.omegaTwo V.omegaTwo B ∧ Universal V B V.omegaTwo F

/-- Read the topology from the same filter that interprets all the names.
The table of ground decisions is retained for the power and decoding arguments. -/
theorem displayed_pages (g : Generic s.order G) (h : o ∈ G) {F : V.obj}
    (r : ∀ y, g.mem y (g.name F) ↔ ∃ p ∈ G, inc g o p = y) :
    let E := space g h
    let X := E.power E.omega
    ∃ Z D, E.Product X X Z ∧ Sigma E.toSets X Z D ∧
      s.pages.Reads s.order g o s.code (Glass.System.axioms g h) Z D := by
  let E := space g h
  obtain ⟨Z,b⟩ := E.cartesian (E.power E.omega) (E.power E.omega)
  obtain ⟨D,m,σ,law⟩ := sigma (g.name F) b
  obtain ⟨L,l,w⟩ := labels g h r
  refine ⟨Z,D,b,σ,m,L,l,?_⟩
  intro x y hx hy safe n hn
  have a : E.mem (inc g o x) E.omegaTwo := (inc_mem s.code g h _ _).mpr hx
  have b : E.mem (inc g o y) E.omegaTwo := (inc_mem s.code g h _ _).mpr hy
  have c : E.mem (inc g o n) E.omega := (inc_mem s.code g h _ _).mpr hn
  have e (j) := windows (x:=x) (y:=y) (n:=n) (m:=j) (U:=E.ev L (inc g o x))
    (W:=E.ev L (inc g o y)) g h r (fun _ k => w _ _ hx k) (fun _ k => w _ _ hy k)
  refine (law _ _ (ev_mem l a) (ev_mem l b) _ c).trans (Iff.trans ?_ (trace g hx hy safe hn))
  constructor
  · rintro ⟨k,hk,u⟩
    obtain ⟨j,hj,rfl⟩ := (inc_members g h V.omega _).mp hk
    exact ⟨j,hj,mt (e j).mpr u⟩
  rintro ⟨j,hj,u⟩
  exact ⟨inc g o j,(inc_mem s.code g h _ _).mpr hj,mt (e j).mp u⟩

theorem end_quotient (w : Base V T) (a : Guesses V D) (g : Generic s.order G) (h : o ∈ G) :
    let E := space g h
    ScaleAt E (inc g o T) ∧ Adec E ∧ Displays E ∧ Guesses E (inc g o D) ∧
      ClubGuess E (inc g o D) := by
  let E := space g h
  have z := Glass.System.axioms g h
  obtain ⟨F,r,_,_⟩ := (world s.code g h).interpretation
  obtain ⟨Z,d,b,σ,u⟩ := displayed_pages (s:=s) g h (F:=F) (r g)
  have incl := fun p k => (s.records p).mpr (show s.order.valid p from k).1
  have size := s.coded_size.2
  have l := Tail.Book.lower s.code s.chain incl g h z u
  have t := third_powers w s.code s.chain size g h z l
  have sq := Tail.Book.transfer s.code s.chain incl g h z (Tail.upper w s.code s.chain size g h z) b u
  obtain ⟨B,p⟩ := E.cartesian E.omegaTwo E.omegaTwo
  obtain ⟨d',m⟩ := second_square (V:=E) t.2.1 p b sq
  have y := ccc_guess s.code g h z s.chain a
  exact ⟨t,⟨t.2.2.1,B,d',p,m⟩,⟨Z,d,b,sq,σ⟩,y,y.clubs⟩

end IU1636.Relative
