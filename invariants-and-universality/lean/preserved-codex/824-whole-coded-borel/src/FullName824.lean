import GenericPoint824
import GenericWinner824
import GenericDefeat824
import LiftDefeat824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx
open Syntax UnionCode Run
open IU11121.Forcing (Generic Refines)
variable {V : ZFCModel.{0}} (h : ZF V.toSets) (z : choice V.toSets)
variable {G : Set V.obj} (g : Generic (coinOrder (V:=V) h z) G)
variable {p q f A i b k : V.obj}

open IU11121.Extension
open UnionCode
theorem no_defeated_winner {M : Sets.{0}} (m : ZF M)
    {W E p r U s d x : M.obj} {l b : Bool}
    (w : works M W) (a : strategy M U) (v : wins M E p r U l)
    (u : onBit M s (zero m) ↔ l = true) (y : describes m W s U)
    (rx : real M x) (e : defeat m W E p d x r s b) : False := by
  obtain ⟨_,c,t,o⟩ := e
  have eq := u.symm.trans t
  have ne : l = b := by cases l <;> cases b <;> simp_all only [Bool.false_eq_true,iff_false,iff_true]
  subst b
  have a' := v x rx ((ordinary_play m w a y rx).mp o)
  cases l <;> simp_all only [Bool.false_eq_true,Bool.not_true,Bool.not_false,iff_false,iff_true]

variable {C Q D S W E a T : V.obj}
include h z
/-- A ground positive exception would support an actual generic extension.
There one real simultaneously reads every ground event. Its winning reading
and its uniform counterplay then contradict each other at that same real. -/
theorem maximal_name_full [Countable V.obj]
    (wo : ∀ X, ∃ L, wellOrder V.toSets X L)
    (cl : classes V.toSets C Q D) (cp : code V.toSets p)
    (w : works V.toSets W) (t : turns V.toSets E)
    (m : maximalName h Q D S W E p a b T f) :
    coinNull V.toSets (event V.toSets b) := by
  apply Classical.byContradiction
  intro n
  let P := coinPresentation (V:=V) h z
  have vb : condition V.toSets b := ⟨m.2.2.2.2.1,n⟩
  obtain ⟨J,bj,u,_⟩ := presented_extension P (p:=b) vb
  let j := forcing_inner P u
  obtain ⟨r,rr,e⟩ := generic_real h z u j (H:=filterObj P u) (in_filter P u) wo
  obtain ⟨k,F,F',side,U,y,y',v,win,s,d⟩ := generic_winner (W:=W) h z u t cp rr e
  obtain ⟨q,l,H,qj,cq,o,loss⟩ :=
    generic_defeat h z u wo cl cp w t m bj ((codedMap_iff _).mpr ⟨k,y⟩)
  obtain ⟨a',c⟩ := (codedMap_iff _).mp o
  obtain ⟨H',c'⟩ := j.outside.read_function ((j.code_iff _).mpr c.2.1)
  have bad := lift_defeat j w t cp cq y c y' c' l loss r rr ((e q cq).mpr qj)
  exact no_defeated_winner j.outside (upward j w) v win s d (ZF.real_image c' rr) bad

end Brief824.Degree
