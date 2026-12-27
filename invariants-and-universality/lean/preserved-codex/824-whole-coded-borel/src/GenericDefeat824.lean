import CoinForcing824
import DefeatSet824
import Maximum824

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410 IU11121.Forcing
namespace Brief824.Degree
open Relative Game Approx

variable {V : ZFCModel.{0}} (h : ZF V.toSets) (z : choice V.toSets)
variable {G : Set V.obj} (g : Generic (coinOrder (V:=V) h z) G)
variable {C Q H S W E p a b T f k : V.obj}

include g in
/-- On the complementary condition every ground-coded strategy reading
has a ground-coded counterplay on a condition in this same filter. -/
theorem generic_defeat (wo : ∀ D, ∃ L, wellOrder V.toSets D L)
    (cl : classes V.toSets C Q H) (cp : code V.toSets p)
    (w : works V.toSets W) (t : turns V.toSets E)
    (m : maximalName h Q H S W E p a b T f) (v : b ∈ G) (mk : codedMap V.toSets k) :
    ∃ (u : V.obj) (side : Bool) (l : V.obj), u ∈ G ∧ code V.toSets u ∧
      codedMap V.toSets l ∧ ∀ r, real V.toSets r → event V.toSets u r →
        Game.defeat h W E p u (V.app l r) r (V.app k r) side := by
  obtain ⟨D,dom⟩ := defeat_set h cp w t mk
  obtain ⟨s,sg,hit|miss⟩ := g.ground D
  · obtain ⟨cs,side,l,ml,e⟩ := (dom s).mp hit
    exact ⟨s,side,l,sg,cs,ml,e⟩
  obtain ⟨d,_,db,ds⟩ := g.directed b v s sg
  obtain ⟨R,n⟩ := name_of_read h z wo cl mk
  have step := m.2.2.2.2.2.2 d ⟨db.1,db.2.2⟩ R k n
  obtain ⟨side,_,u,l,_,_,_,cu,ml,_,e,_⟩ := step.2
  have ud : Refines (coinOrder (V:=V) h z) u d :=
    ⟨cu,db.1,ae_of h fun r rr i => (e r rr i).1⟩
  exact False.elim (miss u (ud.trans ds) ((dom u).mpr
    ⟨cu.1,side,l,ml,fun r rr i => ⟨i,(e r rr i).2⟩⟩))
end Brief824.Degree
