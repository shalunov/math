import IU13BMountSeeds
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F H T R P G X J B Y σ ρ L D : M.obj}

theorem Plane.countably_closed (p : Plane M Q κ Λ E F H T R P G)
    (proj : OrderProjection M κ Λ F H) (q : HasLists M Q Q) (l : HasLists M X X)
    (reg : RegularCut M X Λ J B) (w : M.mem M.omega Λ) (x : Fragment M X) (share : M.sub B P)
    (u : Fragment M P) (bp : Bounds M P) : HasLists M P P := by
  have sub := all_lists_below (reg.lists w x l) reg.ordinals
  have labels : HasLists M P Λ := fun _ m => share _ (sub _ m)
  obtain ⟨d,dq,id',same⟩ := p.loc.choice (fun _ _ i y => y = i) (equal M 5 4)
    _ p.crit _ p.crit _ p.crit (fun i ik => ⟨i,ik,rfl⟩)
  exact p.lists q u bp labels w dq id' same (p.seed_value proj dq id' same)

theorem Shifted.countably_closed
    (c : Shifted M Q σ κ ρ E F T R P G)
    (cube : Cube M (M.app σ κ) (M.app σ ρ) (M.app σ E) (M.app σ F) (M.app σ H))
    (proj : OrderProjection M (M.app σ κ) (M.app σ ρ) (M.app σ F) (M.app σ H))
    (rect : Rectangles M Q (M.app σ κ) (M.app σ E) (M.app σ F))
    (dom : TestDomain M Q (M.app σ κ) (M.app σ F))
    (dec : Decoder M Q (M.app σ κ) (M.app σ ρ) (M.app σ E) (M.app σ F) L D)
    (kq : M.mem (M.app σ κ) Q) (loc : Local M Q) (bq : Bounds M Q)
    (q : HasLists M Q Q) (l : HasLists M X X) (x : Fragment M X)
    (issuer : Elementary M Y X σ) (old : RegularCut M Y ρ J B)
    (w : M.mem M.omega ρ) (sy : M.mem (M.succ ρ) Y)
    {A e j α I : M.obj} (selected : Selected M P A e B ρ (M.app σ ρ) (M.app σ B) σ j α I)
    {Z N π i : M.obj} (pred : Elementary M Z Q π) (tz : M.isTrans Z)
    (wz : M.mem M.omega Z) (ultra : Elementary M Z N i) (tn : M.isTrans N)
    (outer : Elementary M N P j) : Bounds M P ∧ HasLists M P P := by
  have p : Plane M Q (M.app σ κ) (M.app σ ρ) (M.app σ E) (M.app σ F) (M.app σ H) T R P G :=
    ⟨c.toCarrier,cube,rect,dom,loc,bq,kq,dec.full,
     fun _ _ a b => (c.exactRead _ _ a b).1,fun _ _ a b => (c.exactRead _ _ a b).2⟩
  obtain ⟨r,w'⟩ := regular_image old w issuer x.trans sy
  have bz := (bounds_transfer pred tz loc.trans wz).mpr bq
  have bn := (bounds_transfer ultra tz tn wz).mp bz
  have bp := (bounds_transfer outer tn c.trans (ultra.1.2 _ wz).1).mp bn
  exact ⟨bp,p.countably_closed proj q l r w' x selected.lower selected.stage.toFragment bp⟩
end IU13B1.Neeman
