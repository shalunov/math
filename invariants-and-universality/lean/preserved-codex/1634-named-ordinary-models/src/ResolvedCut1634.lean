import VerticalCut1634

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
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

include B v s in
theorem GView.crop_above (h : GView C p f g u) (m : GView C q d e r)
    (l : pair (GData p f g u) (GData q d e r) ∈ C.graph.orderCode) (k : K ∈ b) (y : d ⊆ K) :
    pair (GData p (Slice K f) (EdgeSlice K f g) (Crop M K u))
      (GData q d e r) ∈ C.graph.orderCode := by
  obtain ⟨a,t,r'⟩ := graph_le C l
  refine gdata_order B (h.vertical B v s k) m a
    ⟨fun _ z => mem_sep.mpr ⟨t.1 z,y z⟩,fun _ j _ n =>
      (edge_slice_iff (y j) (y n) h.graph).trans (t.2 _ j _ n)⟩ ?_
  intro z n
  obtain ⟨i,_,A,_,rfl⟩ := mem_prod.mp (m.entries.2.1 n)
  obtain ⟨im,am⟩ := B.unpair (B.transitive m.entries.1 n)
  obtain ⟨z,d,w⟩ := m.targets B v s _ im _ am n
  exact (crop_at B h.entries.1).mpr ⟨r' n,_,y d,w⟩

include B in
theorem PriorSign.crop (h : GView C p f g u) (m : PriorSign P J i x y w (GData p f g u))
    (a : w ⊆ K) (km : K ∈ M) (im : i ∈ M) :
    PriorSign P J i x y w (GData p (Slice K f) (EdgeSlice K f g) (Crop M K u)) :=
  prior_sign_iff.mpr ((prior_sign_iff.mp m).imp
    (fun l => l.crop B a km im h.dom h.edges h.graph h.entries)
    (fun l => l.crop B a km im h.dom h.edges h.graph h.entries))

include B v s in
theorem resolved_cut (m : Support M c b a A) (h : GView C q d e r) (n : ReadyList C J A q)
    (k : K ∈ b) (l : d ⊆ K) (w : ∀ i x y, Paint A i x y → y = K) :
    ∃ p f g u, GView C p f g u ∧ f ⊆ K ∧ pair (GData p f g u) (GData q d e r) ∈ C.graph.orderCode ∧
      Resolved P J A u (GData p f g u) ∧ Resolved P J u A (GData p f g u) := by
  obtain ⟨p,f,g,u,t,y,c,z⟩ := resolved_limit B v s m h n
  have km := B.transitive v.second.1 k
  refine ⟨_,_,_,_,t.vertical B v s k,fun _ a => (mem_sep.mp a).2,t.crop_above B v s h y k l,?_,?_⟩
  · intro i x z y a l r j
    obtain ⟨m',a'⟩ := (Paint.crop B t.entries v.second.1).mp r
    have sub : a ⊆ K := fun _ n => v.second.2.1.2.1.1.2.1 _ k _ a' _ n
    exact (c i x z y a l m' j).crop B t sub km (B.unpair (B.transitive m.1 l)).1
  intro i x d y a l r j
  obtain rfl := w i y a r
  exact (z _ _ _ _ _ (crop_sub M _ _ l) r j).crop B t (fun _ t => t) km
    (B.unpair (B.transitive m.1 r)).1

end IU1634.Internal
