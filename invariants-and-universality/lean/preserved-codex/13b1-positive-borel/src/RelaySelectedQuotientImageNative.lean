import RelaySelectedComparisonsNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

private def SelectedAtomicLaw (M : ZFCModel.{0}) (X q F D : M.obj) (b : Bool) :=
  ∀ f, M.mem f X → ∀ g, M.mem g X → ∀ u, M.mem u X → ∀ v, M.mem v X →
    ∀ R, M.mem R X → graphIn M X q f u → graphIn M X q g v →
      ScalarTestIn M X D f g R b → (testAt M b u v ↔ M.mem R F)

private theorem selected_atomic_law_adm (M : ZFCModel.{0}) (b : Bool) :
    Adm M (fun X q => SelectedAtomicLaw M X (q 0) (q 1) (q 2) b) := by
  have test (i j : Nat) : Adm M (fun _ z => testAt M b (z i) (z j)) := by
    cases b
    · exact Emb.member M i j
    · exact Emb.equal M i j
  have f := graphIn_adm_wide M 16 3 8 9 (by decide) (by decide) (by decide)
  have g := graphIn_adm_wide M 16 4 8 10 (by decide) (by decide) (by decide)
  have fq := graphIn_adm_wide M 16 0 3 5 (by decide) (by decide) (by decide)
  have gq := graphIn_adm_wide M 16 0 4 6 (by decide) (by decide) (by decide)
  have sep := ((Emb.member M 8 7).iff
    ((Emb.member M 8 2).and ((f.and (g.and (test 9 10))).some 10 |>.some 9))).all 8
  refine ((fq.imp (gq.imp (sep.imp ((test 5 6).iff (Emb.member M 7 1))))).all 7
    |>.all 6 |>.all 5 |>.all 4 |>.all 3).congr ?_
  intro X z
  simp (disch := decide) only [SelectedAtomicLaw,ScalarTestIn,Function.update_self,Function.update_of_ne]

private theorem selected_test_local {X D A f g R : M.obj} {b : Bool}
    (tx : M.isTrans X) (dx : M.mem D X) (ax : M.mem A X) (rx : M.mem R X)
    (fx : M.mem f X) (gx : M.mem g X) (fm : M.Map f D A) (gm : M.Map g D A) :
    ScalarTestIn M X D f g R b ↔ SeedTest M D R (fun d => testAt M b (M.app f d) (M.app g d)) := by
  have read d (dd : M.mem d D) :
      (∃ u, M.mem u X ∧ ∃ v, M.mem v X ∧ graphIn M X f d u ∧ graphIn M X g d v ∧
        testAt M b u v) ↔ testAt M b (M.app f d) (M.app g d) := by
    have dz := tx _ dx _ dd
    constructor
    · rintro ⟨u,ux,v,vx,fu,gv,t⟩
      rwa [map_at fm ((graphIn_iff tx fx dz ux).mp fu),map_at gm ((graphIn_iff tx gx dz vx).mp gv)]
    · have ux := tx _ ax _ (fm.2 _ dd).1
      have vx := tx _ ax _ (gm.2 _ dd).1
      exact fun t => ⟨_,ux,_,vx,(graphIn_iff tx fx dz ux).mpr (fm.2 _ dd).2,
        (graphIn_iff tx gx dz vx).mpr (gm.2 _ dd).2,t⟩
  constructor
  · intro r d
    exact ⟨fun dr => ((r d (tx _ rx _ dr)).trans (and_congr_right (read d))).mp dr,
      fun p => ((r d (tx _ dx _ p.1)).trans (and_congr_right (read d))).mpr p⟩
  · exact fun t d _ => (t d).trans (and_congr_right fun dd => (read d dd).symm)

/-- Exactness on all image representatives. -/
theorem actual_selected_quotient_image {δ W η R p D F A S T q : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (h' : Inaccessible M η) (v' : levels M η R)
    (pre : Elementary M (M.app W δ) (M.app R η) p)
    (dx : M.mem D (M.app W δ)) (fx : M.mem F (M.app W δ)) (ax : M.mem A (M.app W δ))
    (sx : M.mem S (M.app W δ)) (tx : M.mem T (M.app W δ)) (qx : M.mem q (M.app W δ))
    (chart : ExactSeedQuotient M D F A S T q) :
    ExactSeedQuotient M (M.app p D) (M.app p F) (M.app p A) (M.app p S)
      (M.app p T) (M.app p q) := by
  have tw := v.trans h.1.1 (at_top _ _)
  have tr := v'.trans h'.1.1 (at_top _ _)
  have moved := actual_selected_stock_image h v h' v' pre dx ax sx chart.stock
  have qm := elementary_literal_map_image pre tw tr sx tx qx chart.map
  have qy := (pre.1.2 _ qx).1
  have sy := (pre.1.2 _ sx).1
  have ty := (pre.1.2 _ tx).1
  refine ⟨moved,qm,?_,?_⟩
  · have onto : Adm M (fun X z => ∀ u, M.mem u X → M.mem u (z 0) →
        ∃ f, M.mem f X ∧ M.mem f (z 1) ∧ graphIn M X (z 2) f u) := by
      have g := graphIn_adm_wide M 16 2 4 3 (by decide) (by decide) (by decide)
      exact ((Emb.member M 3 0).imp (((Emb.member M 4 1).and g).some 4)).all 3
    intro u ut
    have uy := tr _ ty _ ut
    obtain ⟨f,fy,fs,fu⟩ := (pre.transfer3 onto tx sx qx).mp (by
      intro x xx xt
      obtain ⟨f,fs,rfl⟩ := chart.onto _ xt
      have fw := tw _ sx _ fs
      exact ⟨_,fw,fs,(graphIn_iff tw qx fw xx).mpr (chart.map.2 _ fs).2⟩) _ uy ut
    exact ⟨f,fs,map_at qm ((graphIn_iff tr qy fy uy).mp fu)⟩
  · intro f g b fs gs
    have law : SelectedAtomicLaw M (M.app W δ) q F D b := by
      intro i ix j jx u ux z zx C cx iu jz test
      have iq := (graphIn_iff tw qx ix ux).mp iu
      have jq := (graphIn_iff tw qx jx zx).mp jz
      have is' := (pair_domain chart.map iq).1
      have js := (pair_domain chart.map jq).1
      have tt := (selected_test_local tw dx ax cx ix jx ((chart.stock _).mp is')
        ((chart.stock _).mp js)).mp test
      rw [← map_at chart.map iq,← map_at chart.map jq]
      exact (chart.atomic _ _ b is' js).trans (seed_accepted_iff_of_test tt)
    have im := (pre.transfer3 (selected_atomic_law_adm M b) qx fx dx).mp law
    have fy := tr _ sy _ fs
    have gy := tr _ sy _ gs
    have uy := tr _ ty _ (qm.2 _ fs).1
    have vy := tr _ ty _ (qm.2 _ gs).1
    obtain ⟨C,test⟩ := actual_seed_atomic_test ((moved _).mp fs) ((moved _).mp gs) b
    have dy := (pre.1.2 _ dx).1
    have cy := rank_subset_mem (b := C) v' dy (fun x xc => ((test _).mp xc).1)
    exact (im _ fy _ gy _ uy _ vy _ cy
      ((graphIn_iff tr qy fy uy).mpr (qm.2 _ fs).2)
      ((graphIn_iff tr qy gy vy).mpr (qm.2 _ gs).2)
      ((selected_test_local tr dy (pre.1.2 _ ax).1 cy fy gy
        ((moved _).mp fs) ((moved _).mp gs)).mpr test)).trans
      (seed_accepted_iff_of_test test).symm

end IU13B2.Dyadic.InternalTree.Loom.RankSets
