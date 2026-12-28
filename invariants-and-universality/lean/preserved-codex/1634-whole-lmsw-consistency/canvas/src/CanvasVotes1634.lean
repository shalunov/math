import CanvasPattern1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
namespace Target
open IU1634.Native.Canvas.System
variable {a : Target V} {g : System V} {M : V.obj}

def assignment (a : Target V) (r M : V.obj) :=
  ∀ i, V.mem i M ↔ V.mem i a.S ∧ V.atPair a.P i r

theorem owns (w : a.assignment r M) (c : a.correct p)
    (hp : Raw V T R p) (hi : V.mem i M) (m : V.mem x a.D) (n : near V p M r i x) : V.atPair a.P i x := by
  rcases n with f|⟨rfl,_⟩
  · exact (c.2.1 _ _ ((w _).mp hi).1 ⟨m,(hp.pt f).2⟩).mp f
  exact ((w _).mp hi).2

theorem contact (w : a.assignment r M) (s : a.Ready g) (d : V.mem r a.D)
    (hp : g.full.valid p) (n : near V p M r i x) : V.atPair g.R i x := by
  rcases n with e|⟨rfl,h⟩
  · exact hp.1.2.2.2.2.1 _ e
  exact s.marks _ _ ((w _).mp h).1 d ((w _).mp h).2

theorem fixed (s : a.Ready g) (w : a.assignment r M) (hp : (g.cut r).valid p)
    (c : a.correct p) (h : a.through p r) (d : V.mem r a.D)
    (bd : Boundary V p r x y) (k : Calls V p M r i x y)
    (dx : V.mem x a.D) (dy : V.mem y a.D) (f : V.atPair a.F x y) :
    g.hit i (g.key x y) p ↔ V.atPair a.E x y := by
  obtain ⟨t,u,l,b,j⟩ := s.source _ _ _ ((w _).mp k.1).1 dx dy
    (owns w c hp.1 k.1 dx k.2.1) (owns w c hp.1 k.1 dy k.2.2) f
  have r₂ := s.vertices.1 _ d
  have law : g.law g.H r i x y t := by
    rcases bd.2.2 with rfl|rfl
    · exact (u.2.2 _ r₂ _ _ ((V.mem_succ _ _).mpr (bd.2.1.imp_left (hp.2.1 _))) b j).1
    exact (u.2.2 _ r₂ _ _ ((V.mem_succ _ _).mpr (bd.1.imp_left (hp.2.1 _))) j b).2
  exact (vote r₂ hp law (fun _ hq m => stronger c h l m hq.2.1)).trans
    (l.2.2.2.2 _ _ (u.1.pt b).2 (u.1.pt j).2)

theorem good (s : a.Ready g) (w : a.assignment r M) (hp : (g.cut r).valid p)
    (c : a.correct p) (h : a.through p r) (d : V.mem r a.D)
    (dom : ∀ x y, V.atPair a.F x y → V.mem x a.D ∧ V.mem y a.D) :
    g.Good p M r a.F a.E := by
  intro x y bd i k
  constructor
  · exact fun f => fixed s w hp c h d bd k (dom _ _ f).1 (dom _ _ f).2 f
  intro no j u
  by_contra ne
  have b := g.below_full hp
  have m := s.overlaps _ _ _ ((w _).mp u.1).1 ((w _).mp k.1).1 ne
    (contact w s d b u.2.1) (contact w s d b k.2.1)
  have n := s.overlaps _ _ _ ((w _).mp u.1).1 ((w _).mp k.1).1 ne
    (contact w s d b u.2.2) (contact w s d b k.2.2)
  exact no (s.double _ _ _ _ ((w _).mp u.1).1 ((w _).mp k.1).1 ne m n
    (owns w c hp.1 u.1 m u.2.1) (owns w c hp.1 u.1 n u.2.2)
    (owns w c hp.1 k.1 m k.2.1) (owns w c hp.1 k.1 n k.2.2))
end Target
end Canvas
end
end IU1634.Native
