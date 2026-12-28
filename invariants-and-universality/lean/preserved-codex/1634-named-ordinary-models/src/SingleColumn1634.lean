import ShadeChoice1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z w q d e r p f g u J F X A D O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

theorem ReadyAt.expand (h : ReadyAt C J i x y q) (a : y ⊆ z) : ReadyAt C J i x z q := by
  intro u w p l k
  obtain ⟨t,b,m,r⟩ := h u w p l k
  exact ⟨t,b,m,r.imp (fun f => f.expand a) (fun f => f.expand a)⟩

include B v in
theorem single_column (k : ImagePermit C F J i x K q) (ic : i ∈ c) (xb : x ∈ b) (kb : K ∈ b) :
    Column C J F {pair i (imageAtom x K)} q K := by
  have tm := atoms_in B.space v.second.1 (B.transitive B.nat omega_zero)
  have n := B.space.pairing (B.transitive v.third.1 ic) (B.transitive tm (image_mem xb kb))
  have m := singleton_in B.space n
  refine ⟨⟨m,fun _ u => (mem_singleton.mp u).symm ▸ pair_mem_prod.mpr ⟨ic,image_mem xb kb⟩,
    _,v.first.2.1.1,B.singleton_bound B.omega_square n⟩,?_,?_,?_⟩
  · intro j A t
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (mem_singleton.mp t)
    exact .inl ⟨x,B.transitive v.second.1 xb,is_img B v.second.1 xb kb⟩
  · intro j y _ a
    exact image_ne_ban (pair_inj.mp (mem_singleton.mp a)).2.symm
  intro j y a
  obtain ⟨rfl,ne⟩ := pair_inj.mp (mem_singleton.mp a)
  obtain ⟨rfl,_⟩ := image_inj ne
  exact k

include B v s in
theorem source_step (h : GView C q d e r) (ic : i ∈ c) (xb : x ∈ b) (kb : K ∈ b)
    (l : d ⊆ K) (k : ImagePermit C F J i x K q) :
    ∃ t : C.graph.Conditions, pair t.val (GData q d e r) ∈ C.graph.orderCode ∧
      Shows M t.val i x K := by
  have a := single_column B v k ic xb kb
  obtain ⟨p,f,g,u,y,m,o,b,e⟩ := resolved_cut B v s a.support h a.ready kb l
    (fun _ _ _ m => a.target m)
  have col := a.lower (graph_le C o).1
  have z := B.transitive B.nat omega_zero
  obtain ⟨Y,ym,ys,n,_⟩ := choose_shading B v s y col b e kb z z (null_sub _)
    (fun _ _ t => (notMem_empty _ t).elim) (by
      intro z _ _ j a b l u t r _ s _
      exact (pair_inj.mp (mem_singleton.mp r)).1.trans (pair_inj.mp (mem_singleton.mp s)).1.symm)
  have ne : K ∉ f := fun a => mem_irrefl _ (m a)
  have j := y.plant B v s col kb ne ym ys n
  refine ⟨⟨_,j.valid⟩,order_mid C.graph (gdata_order B j y (P.locked.refl ⟨_,y.base⟩)
    (star_old ne) (fun _ t => mem_union.mpr (.inl t))) o,?_⟩
  exact (j.shows_iff B).mpr (mem_union.mpr (.inr (mem_singleton.mpr rfl)))

end IU1634.Internal
