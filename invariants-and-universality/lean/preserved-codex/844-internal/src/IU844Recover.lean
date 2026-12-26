import IU844Recode
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b D T P I E N W n i m k l r z s x t y o Y U F V a d h X Q : M}
variable {G : M → M → M → Prop}
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200

namespace Frame
variable (e : Frame w c b D T P I n i E N W t Y G)
include e

/-- Replacing the independent block is single-valued in both directions.
The observed choice of lottery can be read on either side. -/
theorem recover (sw : s ∈ᵐ W) (aw : a ∈ᵐ W)
    (p : Change w c b D P n i E N W G s x y) (q : Change w c b D P n i E N W G a d h) :
    (s = a ∧ x = d) ↔ y = h := by
  obtain ⟨yw,r,z,k,m,rc,zc,sr,yz,rk,zk,⟨L,gl,wi⟩,off,u,v,f,kf,bu,bv,en⟩ := p
  obtain ⟨hw,r',z',k',m',rc',zc',ar,hz,rk',zk',⟨L',gl',wi'⟩,off',u',v',f',kf',
    bu',bv',en'⟩ := q
  have kk : s = a ∨ y = h → k = k' := by
    rintro (rfl|rfl)
    · exact e.sameIndex rc rc' rk rk' (sr.symm.trans ar)
    · exact e.sameIndex zc zc' zk zk' (yz.symm.trans hz)
  by_cases eq : k = k'
  case neg =>
    exact ⟨fun p => absurd (kk (.inl p.1)) eq,fun p => absurd (kk (.inr p)) eq⟩
  subst k'
  obtain ⟨_,un,leg,ran⟩ := e.properties rc rk gl wi
  obtain rfl := un.unique gl gl'
  obtain rfl := wi.unique wi' leg e.zf
  obtain rfl := e.enc.1.unique kf kf'
  have ef := e.enc.2 k f L kf gl
  have gr := ((e.space r).1 rc).1
  have gr' := ((e.space r').1 rc').1
  have gz := ((e.space z).1 zc).1
  have gz' := ((e.space z').1 zc').1
  constructor
  · rintro ⟨rfl,rfl⟩
    have rr := sr.symm.trans ar
    obtain rfl := bu.localEq bu' e.zf e.hw e.hd e.toExperiment.nw wi.1 gr' ran rr
    obtain ⟨j,jp,jv⟩ := en
    obtain ⟨l,lp,lv⟩ := en'
    obtain rfl := e.zf.ordered_unique jp lp
    obtain rfl := ef.2.1 _ _ _ jv lv
    have zz := bv.glue bv' e.zf e.hw e.hd e.toExperiment.nw wi.1 gz gz' e.nw' off off' rr
    exact e.zf.graph_ext ((e.words y).1 yw).1 ((e.words h).1 hw).1
      (yz.trans (zz.trans hz.symm))
  · rintro rfl
    have zz := yz.symm.trans hz
    obtain rfl := bv.localEq bv' e.zf e.hw e.hd e.toExperiment.nw wi.1 gz' ran zz
    obtain ⟨rfl,rfl⟩ := en.inj en' ef.1
    have rr := bu.glue bu' e.zf e.hw e.hd e.toExperiment.nw wi.1 gr gr' e.nw'
      off.symm off'.symm zz
    exact ⟨e.zf.graph_ext ((e.words s).1 sw).1 ((e.words a).1 aw).1
      (sr.trans (rr.trans ar.symm)),rfl⟩

theorem compress (levels : MissLevels w c D T P F) (fu : App F n U)
    (hor : Horizontal c U t V) (xw : Sub X W)
    (meets : ∀ s, s ∈ᵐ X → ∃ r, r ∈ᵐ V ∧ PrefixEq s r N) (prod : Product X Y Q) :
    Injection Q W := by
  have tt : ∀ s x, s ∈ᵐ X → x ∈ᵐ Y → ∃! y, Change w c b D P n i E N W G s x y := by
    intro s x sx xy
    obtain ⟨r,rv,sr⟩ := meets s sx
    obtain ⟨y,chg⟩ := e.build levels fu hor rv sr xy
    exact ⟨y,chg,fun _ p => (e.recover (xw s sx) (xw s sx) p chg).1 ⟨rfl,rfl⟩⟩
  obtain ⟨g,gg,rep⟩ := e.zf.pairMap (FO.change w c b D P n i E N W e.src.1) prod tt
  refine ⟨g,⟨gg,?_⟩,?_⟩
  · intro p y _ py
    obtain ⟨_,_,_,_,_,chg⟩ := (rep p y).1 py
    exact chg.1
  · intro p q y py qy
    obtain ⟨s,x,sx,_,sp,a⟩ := (rep p y).1 py
    obtain ⟨l,d,lx,_,lp,b'⟩ := (rep q y).1 qy
    obtain ⟨rfl,rfl⟩ := (e.recover (xw _ sx) (xw _ lx) a b').2 rfl
    exact e.zf.ordered_unique sp lp

end Frame
end IU844
