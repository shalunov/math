import RelaySelectedComparisonsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

private theorem selected_injective_graph_image {X Y p L T b : M.obj}
    (pre : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (lx : M.mem L X) (ax : M.mem T X) (bx : M.mem b X)
    (el : Elementary M L T b) (bm : M.Map (M.app p b) (M.app p L) (M.app p T)) :
    M.InjOn (M.app p b) (M.app p L) := by
  have adm : Adm M (fun Z q => ∀ x, M.mem x Z → ∀ y, M.mem y Z → ∀ z, M.mem z Z →
      graphIn M Z (q 0) x z → graphIn M Z (q 0) y z → x = y) := by
    have xz := graphIn_adm_wide M 16 0 3 5 (by decide) (by decide) (by decide)
    have yz := graphIn_adm_wide M 16 0 4 5 (by decide) (by decide) (by decide)
    refine ((xz.imp (yz.imp (Emb.equal M 3 4))).all 5 |>.all 4 |>.all 3).congr ?_
    intro Z q
    simp (disch := decide) only [Function.update_self,Function.update_of_ne]
  have src : ∀ x, M.mem x X → ∀ y, M.mem y X → ∀ z, M.mem z X →
      graphIn M X b x z → graphIn M X b y z → x = y := by
    intro x xx y yx z zx xz yz
    have a := (graphIn_iff tx bx xx zx).mp xz
    have c := (graphIn_iff tx bx yx zx).mp yz
    exact el.2.1 _ _ (pair_domain el.1 a).1 (pair_domain el.1 c).1
      ((map_at el.1 a).trans (map_at el.1 c).symm)
  have dst := (pre.transfer3 adm bx bx bx).mp src
  intro x y xl yl eq
  have xy := ty _ (pre.1.2 _ lx).1 _ xl
  have yy := ty _ (pre.1.2 _ lx).1 _ yl
  have zy := ty _ (pre.1.2 _ ax).1 _ (bm.2 _ xl).1
  have by' := (pre.1.2 _ bx).1
  exact dst _ xy _ yy _ zy ((graphIn_iff ty by' xy zy).mpr (bm.2 _ xl).2)
    ((graphIn_iff ty by' yy zy).mpr (eq.symm ▸ (bm.2 _ yl).2))

/-- One bounded formula expresses agreement for every pair of tuples
related by composition with the graph b. -/
private def SelectedTupleTruth (M : ZFCModel.{0}) (X U V b D E : M.obj) :=
  ∀ s, M.mem s X → M.mem s U → ∀ t, M.mem t X → M.mem t V →
    BoundedSeedPull M X s b t → (M.mem s D ↔ M.mem t E)

private theorem selected_tuple_truth_adm (M : ZFCModel.{0}) :
    Adm M (fun X q => SelectedTupleTruth M X (q 0) (q 1) (q 2) (q 3) (q 4)) := by
  have iy := graphIn_adm_wide M 16 6 7 8 (by decide) (by decide) (by decide)
  have ix := graphIn_adm_wide M 16 5 7 9 (by decide) (by decide) (by decide)
  have xy := graphIn_adm_wide M 16 2 9 8 (by decide) (by decide) (by decide)
  have pull := (iy.iff ((ix.and xy).some 9)).all 8 |>.all 7
  have truth := (Emb.member M 5 3).iff (Emb.member M 6 4)
  have test := ((Emb.member M 6 1).imp (pull.imp truth)).all 6
  refine (((Emb.member M 5 0).imp test).all 5).congr ?_
  intro X q
  simp (disch := decide) only [SelectedTupleTruth,BoundedSeedPull,
    Function.update_self,Function.update_of_ne]

private theorem selected_tuple_truth_image {X Y p U V b D E : M.obj}
    (pre : Elementary M X Y p) (ux : M.mem U X) (vx : M.mem V X) (bx : M.mem b X)
    (dx : M.mem D X) (ex : M.mem E X) (src : SelectedTupleTruth M X U V b D E) :
    SelectedTupleTruth M Y (M.app p U) (M.app p V) (M.app p b) (M.app p D) (M.app p E) := by
  let args := push U (push V (push b (push D (M.env E))))
  have inside : ∀ i, i < 5 → M.mem (args i) X := by
    intro i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact ux
    · exact vx
    · exact bx
    · exact dx
    · exact ex
  exact (elementary_transfer_parameters pre (selected_tuple_truth_adm M) 5 args bx inside).mp src

/-- Factor an arbitrary pair in the least closed algebra through both
original tuple spaces. The resulting predicates are images, so their
agreement transfers to all tuples at each internal arity. -/
theorem actual_selected_elementary_image {δ W η R p L T b : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (h' : Inaccessible M η) (v' : levels M η R)
    (pre : Elementary M (M.app W δ) (M.app R η) p)
    (lx : M.mem L (M.app W δ)) (tx : M.mem T (M.app W δ))
    (el : Elementary M L T b) :
    Elementary M (M.app p L) (M.app p T) (M.app p b) := by
  have tr := v.trans h.1.1 (at_top _ _)
  have tr' := v'.trans h'.1.1 (at_top _ _)
  have fix := (actual_selected_omega_fixed pre tr tr' (rank_omega_mem h v)).2
  have bx := rank_map_mem h v lx tx el.1
  have bm := elementary_literal_map_image pre tr tr' lx tx bx el.1
  refine ⟨bm,selected_injective_graph_image pre tr tr' lx tx bx el bm,?_⟩
  intro n nw U' V' cu' cv' D' E' least s t su tv matching
  have nx := tr _ (rank_omega_mem h v) _ nw
  have space {A C : M.obj} (ax : M.mem A (M.app W δ)) (cc : codes M n A C) :
      M.mem C (M.app W δ) ∧ codes M n (M.app p A) (M.app p C) := by
    obtain ⟨P,prod⟩ := M.cartesian n A
    have cx := rank_subset_mem v (rank_power_mem h v (limit_rank_product_object h v nx ax prod))
      (show M.sub C (M.power P) from fun f fc => (M.laws.power_spec _ _).mpr
        (fun z zf => (prod _).mpr ((LevyGraph.of_map ((cc _).mp fc)).1 _ zf)))
    have image := actual_selected_stock_image h v h' v' pre nx ax cx cc
    rw [fix _ nw] at image
    exact ⟨cx,image⟩
  obtain ⟨U,cu⟩ := M.map_space n L
  obtain ⟨V,cv⟩ := M.map_space n T
  obtain ⟨ux,imU⟩ := space lx cu
  obtain ⟨vx,imV⟩ := space tx cv
  have eqU : U' = M.app p U := M.laws.ext _ _ (fun f => (cu' f).trans (imU f).symm)
  have eqV : V' = M.app p V := M.laws.ext _ _ (fun f => (cv' f).trans (imV f).symm)
  subst U' V'
  obtain ⟨D,left,rest⟩ := least_closed_factors cu' cu cv' least
  obtain ⟨E,middle,right⟩ := least_closed_factors cu cv cv' rest
  have rev : ∀ G, Closed M n L (M.app p L) U (M.app p U) G → M.atPair G D D' := by
    intro G gc
    obtain ⟨H,hc,swap⟩ := actual_closed_relation_swap gc
    exact (swap _ _).mp (left _ hc)
  obtain ⟨dx,rfl⟩ := elementary_rank_image_least_relation h v h' v' pre lx fix nw cu cu' rev
  obtain ⟨ex,rfl⟩ := elementary_rank_image_least_relation h v h' v' pre tx fix nw cv cv' right
  have src : SelectedTupleTruth M (M.app W δ) U V b D E := by
    intro a aa au c cc cvm pull
    have pa := (bounded_seed_pull_iff tr aa bx cc).mp pull
    exact el.2.2 _ nw _ _ cu cv _ _ middle _ _ au cvm
      (fun _ ii => seed_pull_function_read ((cu _).mp au) el.1 ((cv _).mp cvm) pa ii)
  have dst := selected_tuple_truth_image pre ux vx bx dx ex src
  have sm := (cu' _).mp su
  have tm := (cv' _).mp tv
  obtain ⟨r,rm,pull⟩ := actual_seed_pull_function sm bm
  have same : r = t := M.map_ext rm tm (fun i ii =>
    (seed_pull_function_read sm bm rm pull ii).trans (matching i ii).symm)
  subst r
  have sy := tr' _ (pre.1.2 _ ux).1 _ su
  have ty := tr' _ (pre.1.2 _ vx).1 _ tv
  exact dst _ sy su _ ty tv ((bounded_seed_pull_iff tr' sy (pre.1.2 _ bx).1 ty).mpr pull)

end IU13B2.Dyadic.InternalTree.Loom.RankSets
