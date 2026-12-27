import IU13BEmbSatDefs

/-! Transport closure of predicate rows and their domain bound.
These tests quantify over all rows of the target relations. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {X N j R S B W : M.obj}

namespace Emb.BisimTest

def SatIn (M : ZFCModel.{0}) (X R S B : M.obj) :=
  ∀ p, M.mem p X → ∀ q, M.mem q X → ∀ x, M.mem x X → ∀ y, M.mem y X →
    Link M X R q p → Link M X B x p → RowIn M X S q x y → Link M X B y q

def KeysIn (M : ZFCModel.{0}) (X B W : M.obj) :=
  ∀ x, M.mem x X → ∀ p, M.mem p X → Link M X B x p → M.mem x W

theorem sat_test (M : ZFCModel.{0}) :
    Adm M (fun X v => SatIn M X (v 0) (v 1) (v 2)) := by
  have r := edge_test M 0 4 3 (by decide) (by decide) (by decide)
  have b := edge_test M 2 5 3 (by decide) (by decide) (by decide)
  have s := row_test M 4 5 6 (by decide) (by decide) (by decide)
  have t := edge_test M 2 6 4 (by decide) (by decide) (by decide)
  exact ((((r.imp (b.imp (s.imp t))).all 6).all 5).all 4).all 3

theorem keys_test (M : ZFCModel.{0}) :
    Adm M (fun X v => KeysIn M X (v 0) (v 1)) := by
  have l := edge_test M 0 2 3 (by decide) (by decide) (by decide)
  exact ((l.imp (member M 2 1)).all 3).all 2

theorem sat_iff (tx : M.isTrans X) (mr : M.mem R X) (ms : M.mem S X) (mb : M.mem B X) :
    SatIn M X R S B ↔ Saturated M R S B := by
  constructor
  · intro h p q x y qp xp row
    have mp := edge_mem tx mr qp
    have mq := key_mem tx mr qp
    obtain ⟨mx,my⟩ := row_mem tx ms row
    exact (link_iff tx mb my mq).mp (h _ mp _ mq _ mx _ my
      ((link_iff tx mr mq mp).mpr qp) ((link_iff tx mb mx mp).mpr xp)
      ((row_iff tx ms mq mx my).mpr row))
  · intro h p mp q mq x mx y my qp xp row
    exact (link_iff tx mb my mq).mpr (h p q x y
      ((link_iff tx mr mq mp).mp qp) ((link_iff tx mb mx mp).mp xp)
      ((row_iff tx ms mq mx my).mp row))

theorem keys_iff (tx : M.isTrans X) (mb : M.mem B X) :
    KeysIn M X B W ↔ Keys M B W := by
  constructor
  · intro h x p t
    have mx := key_mem tx mb t
    have mp := edge_mem tx mb t
    exact h _ mx _ mp ((link_iff tx mb mx mp).mpr t)
  · intro h x mx p mp t
    exact h x p ((link_iff tx mb mx mp).mp t)

end Emb.BisimTest

open Emb.BisimTest

theorem Elementary.saturated (e : Elementary M X N j) (tx : M.isTrans X)
    (tn : M.isTrans N) (mr : M.mem R X) (ms : M.mem S X) (mb : M.mem B X)
    (h : Saturated M R S B) :
    Saturated M (M.app j R) (M.app j S) (M.app j B) :=
  (sat_iff tn (e.1.2 _ mr).1 (e.1.2 _ ms).1 (e.1.2 _ mb).1).mp
    ((e.transfer3 (sat_test M) mr ms mb).mp ((sat_iff tx mr ms mb).mpr h))

theorem Elementary.keys (e : Elementary M X N j) (tx : M.isTrans X)
    (tn : M.isTrans N) (mb : M.mem B X) (mw : M.mem W X) (h : Keys M B W) :
    Keys M (M.app j B) (M.app j W) :=
  (keys_iff tn (e.1.2 _ mb).1).mp
    ((e.transfer3 (keys_test M) mb mw mw).mp ((keys_iff tx mb).mpr h))

end IU13B1.Large
