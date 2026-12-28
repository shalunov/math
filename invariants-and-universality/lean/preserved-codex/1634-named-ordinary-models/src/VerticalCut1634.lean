import EarlyCut1634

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

include B in
theorem Paint.crop (m : Support M c b a r) (bm : b ∈ M) :
    Paint (Crop M K r) i x z ↔ Paint r i x z ∧ z ∈ K := by
  unfold Paint
  rw [crop_at B m.1]
  refine and_congr_right ?_
  intro t
  obtain ⟨_,l,k⟩ := Paint.typed m t
  have g : Lands M (imageAtom x z) z := .inl ⟨_,B.transitive bm l,is_img B bm l k⟩
  exact ⟨fun ⟨_,a,p⟩ => p.unique g ▸ a,fun a => ⟨_,a,g⟩⟩

theorem BlockedAt.crop (B : Ground M l) (rm : r ∈ M) :
    BlockedAt (Crop M K r) i z ↔ BlockedAt r i z ∧ z ∈ K := by
  unfold BlockedAt
  rw [crop_at B rm]
  have g : Lands M (banAtom z) z := .inr rfl
  exact and_congr_right (fun _ => ⟨fun ⟨_,a,p⟩ => p.unique g ▸ a,fun a => ⟨_,a,g⟩⟩)

include B v s in
theorem GView.vertical (h : GView C q d e r) (kb : K ∈ b) :
    GView C q (Slice K d) (EdgeSlice K d e) (Crop M K r) := by
  have km := B.transitive v.second.1 kb
  have n := crop_in B km h.entries.1
  refine s.build B v h.base (domain_slice_in B km h.dom) (edge_domain_slice_in B km h.dom h.edges)
    (h.sliced B v km) (h.entries.shrink B v.first.1 n (crop_sub M K r)) ?_ ?_
  · intro i A t
    have a := h.admits B s (crop_sub M K r t)
    rcases a with ⟨z,m,rfl⟩|⟨x,l,z,m,rfl,p⟩
    · exact .inl ⟨_,mem_sep.mpr ⟨m,((BlockedAt.crop B h.entries.1).mp t).2⟩,rfl⟩
    exact .inr ⟨_,l,_,mem_sep.mpr ⟨m,((Paint.crop B h.entries v.second.1).mp t).2⟩,rfl,p⟩
  intro i A D t u
  have p := h.pair_rule B v.second.1 v.third.1 s.raw s.edges (crop_sub M K r t) (crop_sub M K r u)
  rintro x z rfl
  obtain ⟨l,w⟩ := p x z rfl
  refine ⟨l,?_⟩
  rintro y f rfl a
  obtain ⟨i',j',o⟩ := w _ _ rfl a
  have z' := ((Paint.crop B h.entries v.second.1).mp t).2
  have f' := ((Paint.crop B h.entries v.second.1).mp u).2
  have sub : f ⊆ K := fun _ k => v.second.2.1.2.1.1.2.1 _ kb _ f' _ k
  have im := (B.unpair (B.transitive n t)).1
  have g := edge_slice_iff z' f' h.graph
  exact ⟨mem_sep.mpr ⟨i',z'⟩,mem_sep.mpr ⟨j',f'⟩,
    fun e => (o.1 (g.mp e)).crop B sub km im h.dom h.edges h.graph h.entries,
    fun e => (o.2 (fun k => e (g.mpr k))).crop B sub km im h.dom h.edges h.graph h.entries⟩

end IU1634.Internal
