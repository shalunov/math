import GridWalk1634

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

theorem walk_item (m : pair K w ∈ WalkDomain T U p) :
    K ∈ T.d ∪ U.d ∧ ∃ q d e r, w = GData q d e r ∧ GView C q d e r ∧
      pair q p ∈ P.locked.orderCode ∧ ThroughGrid T U K d e r := by
  obtain ⟨k,f,q,_,d,_,e,_,r,_,l,g,h⟩ := rel_mem.mp m
  obtain rfl := partsG_eq l
  obtain ⟨_,_,_,_,e',n⟩ := graph_view C f
  obtain ⟨rfl,rfl,rfl,rfl⟩ := data_inj e'
  exact ⟨k,_,_,_,_,rfl,n,g,h⟩

include B v s in
theorem empty_view (k : p ∈ P.locked.carrier) : GView C p ∅ ∅ ∅ := by
  have z := B.transitive B.bits zero_digit
  have small : Small M a ∅ := ⟨_,v.first.2.1.1,B.below_sub z B.nat (null_sub _)⟩
  exact s.build B v k z z ⟨null_sub _,small,null_sub _,fun _ t => (notMem_empty _ t).elim⟩
    ⟨z,null_sub _,small⟩ (fun _ _ t => (notMem_empty _ t).elim)
    (fun _ _ _ t => (notMem_empty _ t).elim)

include B v s in
theorem grid_fuse (pm : p ∈ P.locked.carrier) (sm : AtMost M omega D)
    (sub : D ⊆ WalkDomain T U p) (l : LinearOn (WalkOrder T U p) D) :
    ∃ q d e r, GView C q d e r ∧ pair q p ∈ P.locked.orderCode ∧
      ∀ K w, pair K w ∈ D → pair (GData q d e r) w ∈ C.graph.orderCode := by
  by_cases n : ∃ K w, pair K w ∈ D
  · obtain ⟨K,w,m⟩ := n
    obtain ⟨Y,y,t,a⟩ := project_snd B B.omega_square (B.space.union T.view.dom U.view.dom)
      C.graph.carrier_mem sm (fun _ x => walk_sub (sub x))
    have y' : DirectedIn C.graph Y := by
      refine ⟨y.1,t,?_⟩
      intro x i z j
      obtain ⟨u,_,u'⟩ := (a _).mp i
      obtain ⟨w,_,w'⟩ := (a _).mp j
      have b := C.graph.refl ⟨_,t i⟩
      have c := C.graph.refl ⟨_,t j⟩
      rcases l _ u' _ w' with f|f
      · rcases Stride.read (C := C) (rel_mem.mp f).2.2 with ⟨_,rfl⟩|⟨_,o⟩
        · exact ⟨_,i,b,b⟩
        exact ⟨_,i,b,o⟩
      rcases Stride.read (C := C) (rel_mem.mp f).2.2 with ⟨_,rfl⟩|⟨_,o⟩
      · exact ⟨_,j,c,c⟩
      exact ⟨_,j,o,c⟩
    obtain ⟨z,b⟩ := stage_fusion B v C (s.down B v) y' y.2
    obtain ⟨q,d,e,r,eq,k⟩ := graph_view C z.property
    have hit (K w) (j : pair K w ∈ D) : pair (GData q d e r) w ∈ C.graph.orderCode := by
      rw [← eq]
      exact b w ((a w).mpr ⟨_,(walk_item (sub j)).1,j⟩)
    obtain ⟨_,_,_,_,_,rfl,_,o,_⟩ := walk_item (sub m)
    exact ⟨_,_,_,_,k,order_mid P.locked (graph_le C (hit _ _ m)).1 o,hit⟩
  exact ⟨_,_,_,_,empty_view B v s pm,P.locked.refl ⟨_,pm⟩,fun _ _ h => (n ⟨_,_,h⟩).elim⟩

end IU1634.Internal
