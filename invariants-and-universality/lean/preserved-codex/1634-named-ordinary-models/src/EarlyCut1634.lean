import TargetCut1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z w q d e r p f g u J F X A O H K : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t)

theorem edge_slice_iff (l : x ∈ K) (t : y ∈ K) (h : Graph M b a d e) :
    pair x y ∈ EdgeSlice K d e ↔ pair x y ∈ e := by
  refine ⟨fun k => (mem_sep.mp k).1,fun k => ?_⟩
  obtain ⟨u,v⟩ := pair_mem_prod.mp (h.2.2.1 k)
  exact mem_sep.mpr ⟨k,pair_mem_prod.mpr ⟨mem_sep.mpr ⟨u,l⟩,mem_sep.mpr ⟨v,t⟩⟩⟩

theorem edge_induces (h : Graph M b a d e) : Induces d e (Slice K d) (EdgeSlice K d e) :=
  ⟨fun _ m => (mem_sep.mp m).1,fun _ m _ n =>
    (edge_slice_iff (mem_sep.mp m).2 (mem_sep.mp n).2 h).symm⟩

include B v in
theorem GView.sliced (km : K ∈ M) (h : GView C q d e r) :
    Graph M b a (Slice K d) (EdgeSlice K d e) := by
  have u := edge_induces (K := K) h.graph
  have s := (v.steps B).1
  have t := s.reduce B h.dom h.graph.2.1
  have m := domain_slice_in B km h.dom
  refine ⟨fun _ l => h.graph.1 (u.1 l),⟨_,s.next.1,
    B.compose m B.nat (B.below_sub m h.dom u.1) t⟩,fun _ t => (mem_sep.mp t).2,?_⟩
  intro x l
  obtain ⟨a,b⟩ := h.graph.2.2.2 x (u.1 l)
  exact ⟨(u.2 _ l _ l).mp a,fun _ n k => (u.2 _ n _ l).mp (b _ (u.1 n) ((u.2 _ l _ n).mpr k))⟩

include B in
theorem EarlySign.crop {v : Bool} (h : EarlySign P J i x y w (Front M i q d e r) v)
    (k : w ⊆ K) (km : K ∈ M) (im : i ∈ M)
    (dm : d ∈ M) (em : e ∈ M) (m : Graph M b a d e) (n : Support M c b a r) :
    EarlySign P J i x y w (Front M i q (Slice K d) (EdgeSlice K d e) (Crop M K r)) v := by
  obtain ⟨U,l,V,t,j,u,um,f,s,a⟩ := h
  have tiny := s
  obtain ⟨_,_,_,t',_,m',_,n',eq,w',target⟩ := s
  obtain rfl := partsG_eq eq
  obtain ⟨base,g,r'⟩ := raw_parts P.locked a
  refine ⟨U,l,V,t,j,_,um,f,tiny,raw_full B P.locked (domain_slice_in B km dm)
    (edge_domain_slice_in B km dm em) (trunc_in B im (crop_in B km n.1)) t' m' n'
    base ⟨fun _ x => mem_sep.mpr ⟨g.1 x,k (w' x)⟩,fun _ l _ p =>
      (edge_slice_iff (k (w' l)) (k (w' p)) m).trans (g.2 _ l _ p)⟩ ?_⟩
  intro z u
  have p := r' u
  have l := (trunc_cut M i r).1 p
  obtain ⟨j,_,A,_,rfl⟩ := mem_prod.mp (n.2.1 l)
  obtain ⟨jm,am⟩ := B.unpair (B.transitive n.1 l)
  obtain ⟨x,q,s⟩ := target _ jm _ am u
  exact (trunc_mem jm am).mpr ⟨(crop_at B n.1).mpr ⟨l,_,k (w' q),s⟩,((trunc_mem jm am).mp p).2⟩

end IU1634.Internal
