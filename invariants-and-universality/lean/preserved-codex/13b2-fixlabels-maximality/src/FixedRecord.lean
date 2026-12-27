import FixedNames
/-! Retain the original witnesses of the ground-copy theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.FixLabels
variable {V : ZFCModel.{0}}

variable {G : Set V.obj} {A : Stock V} {N π f d r D R : V.obj}

structure Stored (A : Stock V) (π f d r D R : V.obj) : Prop where
  real : V.mem r (C V)
  sub : V.sub D A.Q
  count : Count V D
  roster : Roster V D R
  written : Written V π f R r
  pair : V.atPair d r R
  decode : V.app d r = R

structure Original (g : Generic (first V) G) (A : Stock V) (π f d r D R : V.obj)
    (U L : (Ext g).obj) : Prop extends Stored A π f d r D R where
  set_image : (emb g).j D = U
  rows_image : (emb g).j R = L
  writes : Written (Ext g) ((emb g).j π) ((emb g).j f) L ((emb g).j r)
  graph : (Ext g).atPair ((emb g).j d) ((emb g).j r) L
  decoded : (Ext g).app ((emb g).j d) ((emb g).j r) = L
  row : ∀ i q, (Ext g).atPair L ((emb g).j i) ((emb g).j q) ↔ V.atPair R i q
  member : ∀ q, (Ext g).mem ((emb g).j q) U ↔ V.mem q D
  all_entries : ∀ z, (Ext g).mem z U ↔ ∃ q, V.mem q D ∧ (emb g).j q = z
  range : ∀ q, V.mem q D ↔ ∃ i, V.mem i V.omega ∧ V.atPair R i q

theorem unpack (g : Generic (first V) G) {U L : (Ext g).obj}
    (h : GroundCopy g A.Q π f d U L) : ∃ r D R, Original g A π f d r D R U L := by
  obtain ⟨r,D,R,hr,b,c,l,w,k,a,s,t,e,m,j,o,u,y,z⟩ := h
  exact ⟨r,D,R,⟨hr,b,c,l,w,k,a⟩,s,t,e,m,j,o,u,y,z⟩

theorem current (g : Generic (first V) G) {U L : (Ext g).obj}
    (orig : Original g A π f d r D R U L)
    (l : Roster (Ext g) U L) (h : Maximal (refresh A g) (g.name N) U) :
    Evaluated g A N d r D R := by
  unfold Evaluated
  dsimp only
  rw [orig.set_image,orig.rows_image]
  have real := ((emb g).mem _ _).mpr orig.real
  rw [real_image] at real
  exact ⟨real,orig.graph,l,l.range_eq,h⟩

end IU13B2.Dyadic.FixLabels
