import IU844Patch
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b D T P I E N W n i m k l r z s x t y o Y U F V : M}
variable {G : M → M → M → Prop}
set_option maxHeartbeats 34000000
set_option maxRecDepth 6800

/-- The encoder acts only within one independent block. -/
def Recoded (w b D n E r z k m x : M) : Prop :=
  ∃ u v f, App E k f ∧ Block w D n m b r u ∧ Block w D n m b z v ∧ Encode f x u v

def Change (w c b D P n i E N W : M) (G : M → M → M → Prop) (s x y : M) : Prop :=
  y ∈ᵐ W ∧ ∃ r z k m,
    r ∈ᵐ c ∧ z ∈ᵐ c ∧ PrefixEq s r N ∧ PrefixEq y z N ∧
    OfferAt P i r k ∧ OfferAt P i z k ∧ (∃ L, G n k L ∧ Width w L m) ∧
    SameOff w D n m r z ∧ Recoded w b D n E r z k m x

theorem FO.recoded (w b D n E : M) {α : Type} {a d j m x : (α → M) → M}
    (ha : TermD a) (hd : TermD d) (hj : TermD j) (hm : TermD m) (hx : TermD x) :
    PredD (fun v => Recoded w b D n E (a v) (d v) (j v) (m v) (x v)) := by
  unfold Recoded
  repeat' first | apply FO.block | apply FO.encode | in_step

theorem FO.change (w c b D P n i E N W : M) (dg : Internal₃ G) :
    Internal₃ (Change w c b D P n i E N W G) := by
  intro α s x y hs hx hy
  unfold Change
  repeat' first | apply FO.pref | apply FO.offerAt | apply dg | apply FO.width |
    apply FO.sameOff | apply FO.recoded | in_step

structure Frame (w c b D T P I n i E N W t Y : M) (G : M → M → M → Prop)
    : Prop extends Experiment w c b D T I P n i G where
  nw' : N ∈ᵐ w
  words : FuncSpace N b W
  ready : ∀ r, r ∈ᵐ c → Ready w c D P n i G r N
  enc : Encoders N n t Y G E

namespace Frame
variable (e : Frame w c b D T P I n i E N W t Y G)
include e

theorem sameIndex {a d : M} (ar : a ∈ᵐ c) (dr : d ∈ᵐ c) (ak : OfferAt P i a k)
    (dl : OfferAt P i d l) (eq : PrefixEq a d N) : k = l := by
  obtain ⟨j,_,_,aj,_,_,_,_,stable⟩ := e.ready a ar
  obtain rfl := e.toExperiment.indexUnique ak aj
  exact e.toExperiment.indexUnique (stable d dr eq) dl

theorem properties {L : M} (ar : r ∈ᵐ c) (ak : OfferAt P i r k)
    (gl : G n k L) (wide : Width w L m) :
    k ∈ᵐ N ∧ (∃! B, G n k B) ∧ Legal w c n L ∧ InRange w D n m N := by
  obtain ⟨j,B,d,aj,gb,wi,jn,ran,_⟩ := e.ready r ar
  obtain rfl := e.toExperiment.indexUnique ak aj
  obtain ⟨un,spec⟩ := e.src.2 n k e.toExperiment.nw (e.zf.natSub e.hw e.nw' k jn)
  have leg := (spec L gl).1
  obtain rfl := un.unique gl gb
  obtain rfl := wide.unique wi leg e.zf
  exact ⟨jn,un,leg,ran⟩

theorem build (levels : MissLevels w c D T P F) (fu : App F n U)
    (hor : Horizontal c U t V) (rs : r ∈ᵐ V) (sr : PrefixEq s r N) (xy : x ∈ᵐ Y) :
    ∃ y, Change w c b D P n i E N W G s x y := by
  obtain ⟨rc,_,p,A,rp,⟨d,j,k,l,dd,sj,pk,pl,dec⟩,miss⟩ :=
    (levels.at_pair e.zf fu).1 ((hor r).1 rs).2
  obtain rfl := e.hd.1.1.unique e.time dd
  have play := e.play.2 r p rp
  obtain ⟨L,m,u,B,gl,wi,bu,ub,first⟩ := play.2.2 n i j k l e.time sj pk pl
  obtain ⟨kn,_,leg,_⟩ := e.properties rc ⟨p,rp,pk⟩ gl wi
  obtain rfl := (e.table.read e.toExperiment.nw (e.zf.natSub e.hw e.nw' k kn) first.1).unique
    dec first.2.1
  obtain ⟨f,kf⟩ := e.enc.1.total kn
  obtain ⟨v,C,en,vc⟩ := (e.enc.2 k f L kf gl).2.2 x u A xy ub miss
  obtain ⟨_,fs,lg⟩ := leg.shape e.zf wi e.bits
  obtain ⟨z,mz,off,bv⟩ := e.hd.patch e.zf e.hw e.toExperiment.nw wi.1 ((e.space r).1 rc)
    ((fs v).1 (lg.domain vc))
  have zc := (e.space z).2 mz
  obtain ⟨q,zq⟩ := e.play.1.total zc
  obtain ⟨_,win⟩ := e.strategy
  have qk := play.fresh (e.play.2 z q zq) e.src e.zf e.hw e.hd e.bits mz win e.time wi.1 off pk
  obtain ⟨y,my,yz⟩ := e.zf.initial mz (e.zf.natSub e.hw e.nw')
  exact ⟨y,(e.words y).2 my,r,z,k,m,rc,zc,sr,yz,⟨p,rp,pk⟩,⟨q,zq,qk⟩,
    ⟨L,gl,wi⟩,off,u,v,f,kf,bu,bv,en⟩

end Frame
end IU844
