import RelaySharedCopyReceiversNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets

variable {M : ZFCModel.{0}}

/-- Read both functions at the same point using only their graphs. -/
private def SelectedSeedTest (M : ZFCModel.{0}) (D F f g : M.obj) (b : Bool) :=
  ∃ C, M.mem C F ∧ ∀ x, M.mem x C ↔ M.mem x D ∧
    ∃ u v, M.atPair f x u ∧ M.atPair g x v ∧ testAt M b u v

private theorem selected_seed_test_iff {D F A f g : M.obj}
    (fm : M.Map f D A) (gm : M.Map g D A) (b : Bool) :
    SelectedSeedTest M D F f g b ↔ modSeed M D F f g b := by
  have read x : (M.mem x D ∧ ∃ u v, M.atPair f x u ∧ M.atPair g x v ∧ testAt M b u v) ↔
      M.mem x D ∧ testAt M b (M.app f x) (M.app g x) := by
    refine and_congr_right fun xd => ?_
    constructor
    · rintro ⟨u,v,xu,xv,t⟩
      rw [map_at fm xu,map_at gm xv]
      exact t
    · exact fun t => ⟨_,_,(fm.2 _ xd).2,(gm.2 _ xd).2,t⟩
  constructor
  · rintro ⟨C,cf,h⟩
    exact ⟨C,cf,fun x => (h _).trans (read x)⟩
  · rintro ⟨C,cf,h⟩
    exact ⟨C,cf,fun x => (h _).trans (read x).symm⟩

/-- A single formula checks the entire triple, including surjectivity and
the two atomic tests on the literal function stock. -/
private def SelectedQuotientGraph (M : ZFCModel.{0}) (D F A S T q : M.obj) :=
  (∀ f, M.mem f S ↔ M.Map f D A) ∧ M.Map q S T ∧
  (∀ t, M.mem t T → ∃ f, M.mem f S ∧ M.atPair q f t) ∧
  (∀ x, M.mem x T → M.sub x T) ∧
  ∀ f g x y, M.mem f S → M.mem g S → M.atPair q f x → M.atPair q g y →
    (x = y ↔ SelectedSeedTest M D F f g true) ∧
    (M.mem x y ↔ SelectedSeedTest M D F f g false)

private theorem selected_quotient_graph_definable (d f a s t q : Nat) :
    M.D (fun r => SelectedQuotientGraph M (r d) (r f) (r a) (r s) (r t) (r q)) := by
  unfold SelectedQuotientGraph SelectedSeedTest testAt
  simp only [Bool.false_eq_true,ite_true,ite_false]
  sets16410

private theorem selected_quotient_graph_iff {D F A S T q : M.obj} :
    SelectedQuotientGraph M D F A S T q ↔
      M.isTrans T ∧ ExactSeedQuotient M D F A S T q := by
  constructor
  · rintro ⟨st,qm,onto,tr,atom⟩
    refine ⟨tr,st,qm,?_,?_⟩
    · intro t tt
      obtain ⟨f,fs,ft⟩ := onto _ tt
      exact ⟨f,fs,map_at qm ft⟩
    · intro f g b fs gs
      have r := atom _ _ _ _ fs gs (qm.2 _ fs).2 (qm.2 _ gs).2
      have fm := (st _).mp fs
      have gm := (st _).mp gs
      cases b
      · exact r.2.trans (selected_seed_test_iff fm gm false)
      · exact r.1.trans (selected_seed_test_iff fm gm true)
  · rintro ⟨tr,c⟩
    refine ⟨c.stock,c.map,?_,tr,?_⟩
    · intro t tt
      obtain ⟨f,fs,rfl⟩ := c.onto _ tt
      exact ⟨f,fs,(c.map.2 _ fs).2⟩
    · intro f g x y fs gs fx gy
      have fm := (c.stock _).mp fs
      have gm := (c.stock _).mp gs
      rw [← map_at c.map fx,← map_at c.map gy]
      exact ⟨(c.atomic _ _ true fs gs).trans (selected_seed_test_iff fm gm true).symm,
        (c.atomic _ _ false fs gs).trans (selected_seed_test_iff fm gm false).symm⟩

private theorem selected_split_product {I A B P N : M.obj}
    (p : M.Product A B P) (nm : M.Map N I P) :
    ∃ L R, M.Map L I A ∧ M.Map R I B ∧
      ∀ i, M.mem i I → M.app N i = M.ordered (M.app L i) (M.app R i) := by
  obtain ⟨U,u⟩ := M.relate I A (M.env N)
    (fun r => ∃ t y, M.atPair (r 2) (r 0) t ∧ t = M.ordered (r 1) y) (by sets16410)
  change M.Rel I A U (fun i x => ∃ t y, M.atPair N i t ∧ t = M.ordered x y) at u
  obtain ⟨V,v⟩ := M.relate I B (M.env N)
    (fun r => ∃ t x, M.atPair (r 2) (r 0) t ∧ t = M.ordered x (r 1)) (by sets16410)
  change M.Rel I B V (fun i y => ∃ t x, M.atPair N i t ∧ t = M.ordered x y) at v
  obtain ⟨L,lm,lr⟩ := select u (by
    intro i ii
    obtain ⟨x,y,xa,_,eq⟩ := (p _).mp (nm.2 _ ii).1
    exact ⟨x,xa,_,y,(nm.2 _ ii).2,eq⟩)
  obtain ⟨R,rm,rr⟩ := select v (by
    intro i ii
    obtain ⟨x,y,_,yb,eq⟩ := (p _).mp (nm.2 _ ii).1
    exact ⟨y,yb,_,x,(nm.2 _ ii).2,eq⟩)
  refine ⟨L,R,lm,rm,?_⟩
  intro i ii
  obtain ⟨a,y,ia,ea⟩ := lr _ ii
  obtain ⟨b,x,ib,eb⟩ := rr _ ii
  have left := (map_at nm ia).trans ea
  have right := (map_at nm ib).trans eb
  have yy := (ordered_inj (M := M) (left.symm.trans right)).2
  exact yy ▸ left

/-- Select one bounded triple for each index, then project that same
selection to the target, quotient evaluation and full function stock. -/
theorem actual_selected_quotient_roster {δ H A I D F : M.obj}
    (h : Inaccessible M δ) (v : levels M δ H)
    (ax : M.mem A (M.app H δ)) (tr : M.isTrans A) (a0 : ∃ a, M.mem a A)
    (dm : M.Map D I (M.app H δ)) (fm : M.Map F I (M.app H δ))
    (uf : ∀ i, M.mem i I → SeedUltra M (M.app D i) (M.app F i))
    (cc : ∀ i, M.mem i I → SeedOmegaIntersection M (M.app D i) (M.app F i)) :
    ∃ L Q S, M.Map L I (M.app H δ) ∧ M.Map Q I (M.app H δ) ∧ M.Map S I (M.app H δ) ∧
      ∀ i, M.mem i I → M.isTrans (M.app L i) ∧
        ExactSeedQuotient M (M.app D i) (M.app F i) A (M.app S i) (M.app L i) (M.app Q i) := by
  let R := M.app H δ
  obtain ⟨P,pp⟩ := M.cartesian R R
  obtain ⟨B,bp⟩ := M.cartesian P R
  obtain ⟨Z,zr⟩ := M.relate I B (push D (push F (M.env A)))
    (fun r => ∃ d f z t q s, M.atPair (r 2) (r 0) d ∧ M.atPair (r 3) (r 0) f ∧
      r 1 = M.ordered z s ∧ z = M.ordered t q ∧ SelectedQuotientGraph M d f (r 4) s t q)
    (by repeat first | apply selected_quotient_graph_definable | apply IU16410.ZFCModel.D.atPair |
          apply IU16410.ZFCModel.D.orderedEq | apply IU16410.ZFCModel.D.both | apply IU16410.ZFCModel.D.some)
  change M.Rel I B Z (fun i w => ∃ d f z t q s, M.atPair D i d ∧ M.atPair F i f ∧
    w = M.ordered z s ∧ z = M.ordered t q ∧ SelectedQuotientGraph M d f A s t q) at zr
  obtain ⟨N,nm,nr⟩ := select zr (by
    intro i ii
    obtain ⟨C,prod⟩ := M.cartesian (M.app D i) A
    have cx := limit_rank_product_object h v (dm.2 _ ii).1 ax prod
    obtain ⟨s,sx,_,stock⟩ := actual_bounded_extender_function_stock v h prod cx
    obtain ⟨t,q,qm,onto,tt,atom⟩ := intrinsic_bounded_seed_transitive (uf _ ii) (cc _ ii) stock tr a0
    have tx := rank_mem_of_small_transitive_onto h v (rank_member_small h v sx) qm onto tt
    have qx := rank_map_mem h v sx tx qm
    have exactQ : ExactSeedQuotient M (M.app D i) (M.app F i) A s t q := by
      refine ⟨stock,qm,onto,?_⟩
      intro f g b fs gs
      cases b
      · exact (atom _ _ fs gs).2
      · exact (atom _ _ fs gs).1
    have tq : M.mem (M.ordered t q) P := (pp _).mpr ⟨t,q,tx,qx,rfl⟩
    exact ⟨_,(bp _).mpr ⟨_,s,tq,sx,rfl⟩,_,_,_,t,q,s,(dm.2 _ ii).2,(fm.2 _ ii).2,
      rfl,rfl,selected_quotient_graph_iff.mpr ⟨tt,exactQ⟩⟩)
  obtain ⟨Z',S,zm,sm,pair⟩ := selected_split_product bp nm
  obtain ⟨L,Q,lm,qm,parts⟩ := selected_split_product pp zm
  refine ⟨L,Q,S,lm,qm,sm,?_⟩
  intro i ii
  obtain ⟨d,f,z,t,q,s,id',if',outer,inner,graph⟩ := nr _ ii
  obtain ⟨ez,es⟩ := ordered_inj (M := M) (outer.symm.trans (pair _ ii))
  rw [ez] at inner
  obtain ⟨et,eq⟩ := ordered_inj (M := M) (inner.symm.trans (parts _ ii))
  rw [← map_at dm id',← map_at fm if',es,et,eq] at graph
  exact selected_quotient_graph_iff.mp graph

end IU13B2.Dyadic.InternalTree.Loom.RankSets
