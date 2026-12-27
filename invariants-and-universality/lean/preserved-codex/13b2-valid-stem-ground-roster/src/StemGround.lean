import StemReals
/-! Ground witnesses for every given internal roster, not just the
existence of a possibly different enumeration of the same set. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.StemCode
variable {V : ZFCModel.{0}}

variable {G : Set V.obj} {Q π f d D R : V.obj}

theorem Roster.count (a : Roster V D R) : Count V D := by
  obtain ⟨L,l⟩ := V.relate D V.omega (V.env R)
    (fun x => V.atPair (x 2) (x 1) (x 0)) (by int16410)
  change V.Rel D V.omega L (fun q i => V.atPair R i q) at l
  exact disjoint_codes l (fun q h => (a.range_eq _).mp h)
    (fun _ _ _ _ _ _ u v => a.unique u v)

def GroundCopy (g : Generic (first V) G) (Q π f d : V.obj) (U L : (Ext g).obj) :=
  let e := emb g
  ∃ r D R, V.mem r (C V) ∧ V.sub D Q ∧ Count V D ∧ Roster V D R ∧
    Written V π f R r ∧ V.atPair d r R ∧ V.app d r = R ∧
    e.j D = U ∧ e.j R = L ∧
    Written (Ext g) (e.j π) (e.j f) L (e.j r) ∧
    (Ext g).atPair (e.j d) (e.j r) L ∧ (Ext g).app (e.j d) (e.j r) = L ∧
    (∀ i q, (Ext g).atPair L (e.j i) (e.j q) ↔ V.atPair R i q) ∧
    (∀ q, (Ext g).mem (e.j q) U ↔ V.mem q D) ∧
    (∀ z, (Ext g).mem z U ↔ ∃ q, V.mem q D ∧ e.j q = z) ∧
    (∀ q, V.mem q D ↔ ∃ i, V.mem i V.omega ∧ V.atPair R i q)

theorem ground_copy (g : Generic (first V) G) (p : Book V Q π f) (a : Decoder V Q π f d)
    {U L : (Ext g).obj} (s : (Ext g).sub U ((emb g).j Q)) (l : Roster (Ext g) U L) :
    GroundCopy g Q π f d U L := by
  let e := emb g
  obtain ⟨r,hr,w,rfl⟩ := old_roster_code g p a s l
  obtain ⟨D,h,rfl,y⟩ := range_descends g s l
  obtain ⟨_,_,m⟩ := a.1
  have b := reflect_roster g (a.2 _ hr) l
  have pair := (m.2 _ hr).2
  exact ⟨r,D,_,hr,h,b.count,b,written_down g p w,pair,rfl,rfl,rfl,w,
    (e.graph _ _ _).mpr pair,decode_absolute g a hr,e.graph _,fun _ => e.mem _ _,e.members _,y⟩

end IU13B2.Dyadic.StemCode
