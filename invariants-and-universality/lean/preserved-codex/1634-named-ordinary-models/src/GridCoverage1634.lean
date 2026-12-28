import GridFusion1634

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

def ReachedVertex (D K : ZFSet.{u}) := ∃ x w, pair x w ∈ D ∧ (K = x ∨ K ∈ x)

theorem in_vertices (k : K ∈ T.d ∪ U.d) : K ∈ b :=
  (mem_union.mp k).elim (fun n => T.view.graph.1 n) (fun n => U.view.graph.1 n)

include B in
theorem reach_task (sub : D ⊆ WalkDomain T U p)
    (hit : ∀ K w, pair K w ∈ D → pair (GData q d e r) w ∈ C.graph.orderCode)
    (k : K ∈ T.d ∪ U.d) (t : ReachedVertex D K) :
    Met M (GridOf T U) (T.e ∪ U.e) (GPool T U) K d e r := by
  obtain ⟨x,y,m,f⟩ := t
  obtain ⟨_,_,_,_,_,rfl,_,_,n⟩ := walk_item (sub m)
  obtain ⟨_,j,o⟩ := graph_le C (hit _ _ m)
  exact (n.2 K (B.transitive (B.space.union T.view.dom U.view.dom) k) k f).extend j o

include B v s in
theorem reach_all (t : Coherent T U) (sub : D ⊆ WalkDomain T U p)
    (maxi : ∀ x ∈ WalkDomain T U p, (∀ y ∈ D, pair x y ∈ WalkOrder T U p) → x ∈ D)
    (base : ∀ y, pair y p ∈ P.locked.orderCode → Overlap T U y)
    (h : GView C q d e r) (l : pair q p ∈ P.locked.orderCode)
    (hit : ∀ K w, pair K w ∈ D → pair (GData q d e r) w ∈ C.graph.orderCode) :
    ∀ K ∈ T.d ∪ U.d, ReachedVertex D K := by
  intro K
  refine ZFSet.inductionOn (p := fun K => K ∈ T.d ∪ U.d → ReachedVertex D K) K ?_
  intro k ih km
  by_contra n
  have kb := in_vertices km
  have o := v.second.2.1.2.1.1
  have below {x y} (m : pair x y ∈ D) : x ∈ k := by
    rcases o.2.2 _ kb _ (in_vertices (walk_item (sub m)).1) with u|u|u
    · exact (n ⟨_,_,m,.inr u⟩).elim
    · exact (n ⟨_,_,m,.inl u⟩).elim
    exact u
  have cut := h.vertical B v s kb
  have all (x y) (m : pair x y ∈ D) :
      pair (GData q (Slice k d) (EdgeSlice k d e) (Crop M k r)) y ∈ C.graph.orderCode := by
    obtain ⟨_,_,_,_,_,rfl,w,_,a⟩ := walk_item (sub m)
    apply h.crop_above B v s w (hit x _ m) kb
    intro z u
    rcases a.1 _ (B.transitive w.dom u) u with rfl|u
    · exact below m
    exact o.2.1 _ kb _ (below m) _ u
  obtain ⟨p',f,g,u,w,a,b',j⟩ := step_grid B v s t kb cut
    (fun _ e => base _ (order_mid P.locked e l)) (fun _ e => (mem_sep.mp e).2)
    (fun x i m => reach_task B sub all i (ih _ m i))
  have ka := B.transitive v.second.1 kb
  have wm := B.transitive C.graph.carrier_mem w.valid
  have z : pair k (GData p' f g u) ∈ WalkDomain T U p := by
    refine rel_mem.mpr ⟨km,w.valid,_,w.base_mem,_,w.dom,_,w.edges,_,w.entries.1,w.pieces B,
      order_mid P.locked (graph_le C b').1 l,fun _ _ v => mem_insert_iff.mp (a v),?_⟩
    intro y _ i e
    rcases e with rfl|e
    · exact j
    have g := graph_le C b'
    exact (reach_task B sub all i (ih _ e i)).extend g.2.1 g.2.2
  apply n
  refine ⟨_,_,maxi _ z ?_,.inl rfl⟩
  intro y m
  obtain ⟨x,i,p,g,rfl⟩ := mem_prod.mp (walk_sub (sub m))
  exact rel_mem.mpr ⟨z,sub m,.inr ⟨_,ka,_,wm,_,B.transitive v.second.1 (in_vertices i),
    _,B.transitive C.graph.carrier_mem g,rfl,rfl,below m,order_mid C.graph b' (all _ _ m)⟩⟩

end IU1634.Internal
