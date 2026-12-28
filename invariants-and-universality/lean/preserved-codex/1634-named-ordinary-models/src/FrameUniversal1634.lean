import FrameLabels1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

theorem frame_universal (U : Space M) {b S C L R H I J k F : ZFSet.{u}}
    (a : CodingFrame M b S C L R) (wm : omega ∈ M) (cm : C ∈ M) (lm : L ∈ M)
    (rm : R ∈ M) (zero : ∅ ∈ b) (c : Charts M k b F) (o : OrdinalSet k)
    (cube : Below M (prod k (prod k k)) k) (n : ¬ Below M b k)
    (e : Below M b b) (s : Sides b I J) (im : I ∈ M) (jm : J ∈ M)
    (host : GraphUniversal M b H) (dm : TableFromGraph M b S C L R H ∈ M) :
    UniversalSquare M b (TableFromGraph M b S C L R H) := by
  have bm := c.high
  refine ⟨dm,a.table_function zero,?_⟩
  intro T tm h
  obtain ⟨Z,zm,tag⟩ := tag_table U c o cube n tm h e
  obtain ⟨Y,q,W,pm,w,color⟩ := color_graph U bm cm zm tm wm h tag c.ord a.colors
  obtain ⟨A,am,D,d,a',d',read⟩ := graph_bits U bm wm im jm q.1 pm s w host
  obtain ⟨f,fm,fn,fv⟩ := left_frame U a bm wm lm zm tag am a'
  obtain ⟨g,gm,gn,gv⟩ := right_frame U a bm rm zm tag d d'
  refine ⟨_,fm,_,gm,fn,gn,?_⟩
  intro i l j m u v r t
  obtain ⟨x,xb,p,ps,il,pl,word⟩ := fv _ _ r
  obtain ⟨y,yb,q',qb,jr,jd,qr⟩ := gv _ _ t
  obtain ⟨z,zt,uz⟩ := h.2 _ (pair_mem_prod.mpr ⟨l,m⟩)
  obtain ⟨r',rw,_⟩ := w.2 _ (pair_mem_prod.mpr ⟨l,m⟩)
  obtain ⟨top,tb,tt⟩ := top_tag c.ord xb yb
  have ub := (pair_mem_prod.mp (fn.1 r)).2
  have vb := (pair_mem_prod.mp (gn.1 t)).2
  have hit : MatchesWord M b omega S C L R H (pair u v) z :=
    ⟨_,ub,_,vb,rfl,_,xb,_,ps,pl,_,yb,_,qb,qr,_,tb,tt,_,
      U.down q.1 (pair_mem_prod.mp (w.1 rw)).2,color _ _ _ _ _ _ _ il jr tt zt rw,
      fun _ nw _ ab step => read _ _ _ _ _ _ ((word _ nw _ ab).mp step) jd rw⟩
  intro z'
  exact Iff.trans ⟨fun h' => (uz _ h').symm,fun eq => eq ▸ zt⟩
    (a.table_hit (pair_mem_prod.mpr ⟨ub,vb⟩) (pair_mem_prod.mp (h.1 zt)).2 hit z')

end IU1634.Internal
