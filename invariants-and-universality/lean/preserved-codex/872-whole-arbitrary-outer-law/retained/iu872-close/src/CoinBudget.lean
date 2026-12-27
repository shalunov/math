import MatchResidual

/-! Count two copies by actual disjoint injections inside the model.
The only pigeonhole argument is internal Dedekind finiteness. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 3000000

variable {A B X Y F H f g a b k : V}
include h

theorem coin_case {i : V} (hi : M.E i M.two) :
    i = M.zero ∨ i = M.succ M.zero := by
  rcases h.succ.mp hi with e|e
  · exact .inl ((h.succ.mp e).resolve_left h.empty)
  · exact .inr e

theorem coin_inverse (inj : M.Injects f X Y)
    (onto : ∀ y, M.E y Y → ∃ x, M.App f x y) : ∃ g, M.Injects g Y X := by
  have t (y) (hy : M.E y Y) : ∃ x, M.E x X ∧ M.App f x y ∧ ∀ z, M.E z X → M.App f z y → z = x := by
    obtain ⟨x,a⟩ := onto _ hy
    exact ⟨x,(h.app_mem inj.1 a).1,a,fun _ _ b => inj.2 _ _ _ b a⟩
  obtain ⟨g,fg,eg⟩ := h.function Y X (fun y x => M.App f x y) (by zf_form) t
  exact ⟨g,fg,fun _ _ _ i j => h.app_unique inj.1 ((eg _ _).mp i).2.2 ((eg _ _).mp j).2.2⟩

theorem coin_onto (dx : h.DFin X) (u : M.Injects f X Y) (v : M.Injects g Y X) :
    ∀ y, M.E y Y → ∃ x, M.App f x y := by
  let p := fun x z => ∃ y, M.App f x y ∧ M.App g y z
  have t (x) (hx : M.E x X) : ∃ z, M.E z X ∧ p x z ∧ ∀ w, M.E w X → p x w → w = z := by
    obtain ⟨y,hy,xy,uy⟩ := u.1.2 _ hx
    obtain ⟨z,hz,yz,uz⟩ := v.1.2 _ hy
    refine ⟨z,hz,⟨y,xy,yz⟩,?_⟩
    rintro w _ ⟨a,xa,aw⟩
    exact uz _ (uy _ xa ▸ aw)
  obtain ⟨r,fr,er⟩ := h.function X X p (by unfold p; zf_form) t
  have ir : M.Injects r X X := by
    refine ⟨fr,?_⟩
    intro i j k a b
    obtain ⟨s,is',sk⟩ := ((er _ _).mp a).2.2
    obtain ⟨t,jt,tk⟩ := ((er _ _).mp b).2.2
    exact u.2 _ _ _ is' (v.2 _ _ _ tk sk ▸ jt)
  intro y hy
  obtain ⟨z,hz,yz,_⟩ := v.1.2 _ hy
  obtain ⟨x,xz⟩ := h.df_surjective dx ir hz
  obtain ⟨a,xa,az⟩ := ((er _ _).mp xz).2.2
  exact ⟨x,v.2 _ _ _ az yz ▸ xa⟩

private theorem coin_pair (ua : M.Injects a H A) (ub : M.Injects b H B)
    (sa : M.Sub A F) (sb : M.Sub B F) (dis : ∀ v, M.E v A → ¬ M.E v B) :
    ∃ f, M.Injects f (h.prod H M.two) F ∧
      ∀ z y, M.App f z y → (∃ x, M.App a x y) ∨ M.E y B := by
  let p := fun z y => ∃ x, (z = M.op x M.zero ∧ M.App a x y) ∨
    (z = M.op x (M.succ M.zero) ∧ M.App b x y)
  have t (z) (hz : M.E z (h.prod H M.two)) :
      ∃ y, M.E y F ∧ p z y ∧ ∀ w, M.E w F → p z w → w = y := by
    obtain ⟨x,i,hx,hi,rfl⟩ := h.prod_iff.mp hz
    rcases h.coin_case hi with rfl|rfl
    · obtain ⟨y,hy,ay,uy⟩ := ua.1.2 _ hx
      refine ⟨y,sa _ hy,⟨x,.inl ⟨rfl,ay⟩⟩,?_⟩
      rintro w _ ⟨u,⟨e,uw⟩|⟨e,_⟩⟩
      · exact uy _ ((h.op_inj.mp e).1.symm ▸ uw)
      · exact (h.succ_ne_zero (h.op_inj.mp e).2.symm).elim
    · obtain ⟨y,hy,by',uy⟩ := ub.1.2 _ hx
      refine ⟨y,sb _ hy,⟨x,.inr ⟨rfl,by'⟩⟩,?_⟩
      rintro w _ ⟨u,⟨e,_⟩|⟨e,uw⟩⟩
      · exact (h.succ_ne_zero (h.op_inj.mp e).2).elim
      · exact uy _ ((h.op_inj.mp e).1.symm ▸ uw)
  obtain ⟨f,ff,ef⟩ := h.function _ _ p (by unfold p; zf_form) t
  refine ⟨f,⟨ff,?_⟩,?_⟩
  · intro i j k ik jk
    obtain ⟨x,eq⟩ := ((ef _ _).mp ik).2.2
    obtain ⟨y,eq'⟩ := ((ef _ _).mp jk).2.2
    rcases eq with ⟨rfl,a'⟩|⟨rfl,b'⟩ <;> rcases eq' with ⟨rfl,u⟩|⟨rfl,v⟩
    · exact h.op_inj.mpr ⟨ua.2 _ _ _ a' u,rfl⟩
    · exact (dis _ (h.app_mem ua.1 a').2 (h.app_mem ub.1 v).2).elim
    · exact (dis _ (h.app_mem ua.1 u).2 (h.app_mem ub.1 b').2).elim
    · exact h.op_inj.mpr ⟨ub.2 _ _ _ b' v,rfl⟩
  · intro z y zy
    obtain ⟨x,⟨_,xy⟩|⟨_,xy⟩⟩ := ((ef _ _).mp zy).2.2
    · exact .inl ⟨x,xy⟩
    · exact .inr (h.app_mem ub.1 xy).2

theorem coin_budget (dh : h.DFin H) (sa : M.Sub A F) (sb : M.Sub B F)
    (dis : ∀ v, M.E v A → ¬ M.E v B)
    (cap : M.Injects f F (h.prod H M.two))
    (big : ¬ ∃ g, M.Injects g A H) : ∃ g, M.Injects g B H := by
  apply Classical.byContradiction
  intro no
  obtain ⟨a,ia⟩ := h.markov_reverse dh big
  obtain ⟨b,ib⟩ := h.markov_reverse dh no
  obtain ⟨e,ie,er⟩ := h.coin_pair ia ib sa sb dis
  apply big
  apply h.coin_inverse ia
  intro y hy
  obtain ⟨z,zy⟩ := h.coin_onto (h.df_prod dh (h.df_nat (h.ind.2 _ (h.ind.2 _ h.ind.1))))
    ie cap _ (sa _ hy)
  exact (er _ _ zy).resolve_right (dis _ hy)

/-- Expose the extra price bit as the output tag. -/
theorem coin_price_tag (cap : M.DPrice k F H) :
    ∃ r, M.Injects r (h.prod (h.space (M.succ k) M.two) F) (h.prod H M.two) := by
  obtain ⟨g,ig⟩ := h.dprice_iff.mp cap
  let p := fun x y => ∃ u a v b j, x = M.op u a ∧ M.IsFun v k M.two ∧ M.Sub v u ∧
    M.App u k b ∧ M.App g (M.op v a) j ∧ y = M.op j b
  have t (x) (hx : M.E x (h.prod (h.space (M.succ k) M.two) F)) :
      ∃ y, M.E y (h.prod H M.two) ∧ p x y ∧ ∀ z, M.E z (h.prod H M.two) → p x z → z = y := by
    obtain ⟨u,a,hu,ha,rfl⟩ := h.prod_iff.mp hx
    have fu := h.space_iff.mp hu
    obtain ⟨v,fv,vu⟩ := h.dyadic_restrict (show M.Sub k (M.succ k) from
      fun _ e => h.succ.mpr (.inl e)) fu
    obtain ⟨b,hb,ub,un⟩ := fu.2 _ h.ord_next
    obtain ⟨j,hj,gj,uj⟩ := ig.1.2 _ (h.op_mem.mpr ⟨h.space_iff.mpr fv,ha⟩)
    refine ⟨_,h.op_mem.mpr ⟨hj,hb⟩,⟨u,a,v,b,j,rfl,fv,vu,ub,gj,rfl⟩,?_⟩
    rintro _ _ ⟨u',a',w,d,y,e,fw,wu,ud,gy,rfl⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    obtain rfl := h.dprice_sub_eq fv fw fu vu wu
    exact h.op_inj.mpr ⟨uj _ gy,un _ ud⟩
  obtain ⟨r,fr,er⟩ := h.function _ _ p (by unfold p Sub IsFun; zf_form) t
  refine ⟨r,fr,?_⟩
  intro x x' y xy xy'
  obtain ⟨hx,_,u,a,v,b,j,rfl,fv,vu,ub,gj,rfl⟩ := (er _ _).mp xy
  obtain ⟨hx',_,w,c,d,i,l,rfl,_,dw,wi,gl,e⟩ := (er _ _).mp xy'
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp (ig.2 _ _ _ gj gl)
  exact h.op_inj.mpr ⟨h.dprice_append_eq (h.space_iff.mp (h.op_mem.mp hx).1)
    (h.space_iff.mp (h.op_mem.mp hx').1) fv vu dw ub wi,rfl⟩

theorem coin_price_rest (dh : h.DFin H) (sa : M.Sub A F) (sb : M.Sub B F)
    (dis : ∀ v, M.E v A → ¬ M.E v B) (cap : M.DPrice k F H)
    (big : ¬ M.DPrice (M.succ k) A H) : M.DPrice (M.succ k) B H := by
  obtain ⟨r,ir⟩ := h.coin_price_tag cap
  refine h.dprice_iff.mpr (h.coin_budget (A := h.prod (h.space (M.succ k) M.two) A) dh
    ?_ ?_ ?_ ir (fun e => big (h.dprice_iff.mpr e)))
  · intro z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := h.prod_iff.mp hz
    exact h.op_mem.mpr ⟨hx,sa _ hy⟩
  · intro z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := h.prod_iff.mp hz
    exact h.op_mem.mpr ⟨hx,sb _ hy⟩
  · intro z hz h'
    obtain ⟨x,y,_,hy,rfl⟩ := h.prod_iff.mp hz
    exact dis _ hy (h.op_mem.mp h').2

end IU872.ZF.Ops.Model

