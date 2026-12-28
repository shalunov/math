import PanelSigns1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

variable {T U : GPanel C}

include B v s in
theorem fixed_shading (t : Coherent T U) (kb : K ∈ b) (h : GView C p d e r)
    (m : Overlap T U p) (l : d ⊆ K) (pr : PriorGrid T U K d e r)
    (dec : Resolved P J (Crop M {K} (GPool T U)) r (GData p d e r))
    (rev : Resolved P J r (Crop M {K} (GPool T U)) (GData p d e r)) :
    ∃ Y ∈ M, Y ⊆ d ∧ Shading P J (Crop M {K} (GPool T U)) K p d e r Y ∧
      ∀ z ∈ d, FixedEdge T U K z → (z ∈ Y ↔ pair K z ∈ T.e ∪ U.e) := by
  let W := ZFSet.sep (fun z => pair K z ∈ GridOf T U) b
  let A := ZFSet.sep (fun z => pair K z ∈ T.e ∪ U.e) W
  have km := B.transitive v.second.1 kb
  have tm := grid_in B T U
  have em := B.space.union T.view.edges U.view.edges
  have wm : W ∈ M := B.sep v.second.1 (by internal_def)
  have am : A ∈ M := B.sep wm (by internal_def)
  have fix {z} (zd : z ∈ d) : z ∈ W ↔ FixedEdge T U K z :=
    mem_sep.trans ((and_iff_right (h.graph.1 zd)).trans grid_iff)
  have eq {z} (zd : z ∈ W) : z ∈ A ↔ pair K z ∈ T.e ∪ U.e := mem_sep.trans (and_iff_right zd)
  obtain ⟨Y,ym,ys,w,a⟩ := choose_shading B v s h (pool_column B v s t m kb) dec rev kb wm am
    (fun _ n => (mem_sep.mp n).1)
    (fun _ i j x y z n o => (pr.fixed B v s t h m kb (l i) ((fix i).mp j) x y z n o).imp
      (fun f u => (f u).iff (eq j)) (fun f u => (f u).iff (eq j)))
    (fun _ i j => free_column B v s m h (fun o => j ((fix i).mpr o)))
  exact ⟨_,ym,ys,w,fun _ i j => (a _ i ((fix i).mpr j)).trans (eq ((fix i).mpr j))⟩

include B v s in
theorem step_grid (t : Coherent T U) (kb : K ∈ b) (h : GView C p d e r)
    (m : ∀ y, pair y p ∈ P.locked.orderCode → Overlap T U y)
    (l : d ⊆ K) (pr : PriorGrid T U K d e r) :
    ∃ q f g u, GView C q f g u ∧ f ⊆ insert K K ∧
      pair (GData q f g u) (GData p d e r) ∈ C.graph.orderCode ∧
      Met M (GridOf T U) (T.e ∪ U.e) (GPool T U) K f g u := by
  have col := pool_column B v s t (m _ (P.locked.refl ⟨_,h.base⟩)) kb
  obtain ⟨q,f,g,u,w,b,o,d',r'⟩ := resolved_cut B v s col.support h col.ready kb l
    (fun _ _ _ j => col.target j)
  obtain ⟨a,c,y⟩ := graph_le C o
  have old := pr.extend c y
  obtain ⟨Y,ym,ys,k,j⟩ := fixed_shading B v s t kb w (m q a) b old d' r'
  have ne : K ∉ f := fun t => mem_irrefl _ (b t)
  have u' := w.plant B v s (col.lower a) kb ne ym ys k
  refine ⟨_,_,_,_,u',?_,order_mid C.graph
    (gdata_order B u' w (P.locked.refl ⟨_,w.base⟩) (star_old ne)
      (fun _ h => mem_union.mpr (.inl h))) o,mem_insert _ _,?_,?_⟩
  · intro x m
    exact mem_insert_iff.mpr ((mem_insert_iff.mp m).imp id (fun i => b i))
  · intro z _ n z'
    have f := grid_iff.mp z'
    have zd := (old _ (mem_union.mpr (f.imp And.right And.right)) n).1
    exact ⟨mem_insert_of_mem _ zd,(star_row w.graph ne zd).1.trans (j _ zd f)⟩
  intro i _ A _ n m
  exact mem_union.mpr (.inr ((crop_at B (pool_support B v T U).1).mpr
    ⟨n,_,mem_singleton.mpr rfl,m⟩))
end IU1634.Internal
