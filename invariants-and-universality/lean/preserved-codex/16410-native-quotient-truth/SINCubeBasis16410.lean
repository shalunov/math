import SINNeighborhood16410

/-! An actual internally coded cofinal countable symmetric normal
cube-shrinking base in the given metrizable SIN group. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

private def MulCode (M : ZFCModel.{0}) (f x y z : M.obj) : Prop :=
  ∃ p, p = M.ordered x y ∧ M.atPair f p z

private theorem dMulCode (M : ZFCModel.{0}) (f x y z : Nat) :
    M.D (fun s => MulCode M (s f) (s x) (s y) (s z)) := by
  unfold MulCode
  apply D.some
  exact (D.orderedEq M 0 (x+1) (y+1)).both (D.atPair M (f+1) 0 (z+1))

private theorem mul_code_iff (G : GroupCode M) {x y z : M.obj}
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    MulCode M G.mul x y z ↔ G.prod x y = z := by
  obtain ⟨P,hP,map⟩ := G.binary
  constructor
  · rintro ⟨_,rfl,e⟩
    exact map_at map e
  · rintro rfl
    exact ⟨_,rfl,(map.2 _ ((hP _).mpr ⟨x,y,hx,hy,rfl⟩)).2⟩

private theorem inverse_pair_iff (G : GroupCode M) {x y : M.obj} (hx : M.mem x G.carrier) :
    M.atPair G.inv x y ↔ G.inverse x = y := by
  exact ⟨map_at G.unary,fun eq => eq ▸ (G.unary.2 x hx).2⟩

private def GoodCode (M : ZFCModel.{0}) (A m i e t U W : M.obj) : Prop :=
  M.mem W t ∧ M.mem e W ∧ M.sub W U ∧
  (∀ x y, M.mem x W → M.atPair i x y → M.mem y W) ∧
  (∀ g x ig z y, M.mem g A → M.mem x W → M.atPair i g ig →
    MulCode M m g x z → MulCode M m z ig y → M.mem y W) ∧
  ∀ x y z r s, M.mem x W → M.mem y W → M.mem z W →
    MulCode M m x y r → MulCode M m r z s → M.mem s U

private theorem dGoodCode (M : ZFCModel.{0}) (A m i e t U W : Nat) :
    M.D (fun s => GoodCode M (s A) (s m) (s i) (s e) (s t) (s U) (s W)) := by
  unfold GoodCode
  repeat first | apply dMulCode | apply D.sub | apply D.atPair | apply D.atom | apply D.both |
                 apply D.imp | apply D.every

private theorem good_code_iff (G : GroupCode M) {t U W : M.obj} (top : GroupTopology G t) :
    GoodCode M G.carrier G.mul G.inv G.id t U W ↔
      Neighborhood G t W ∧ M.sub W U ∧ Symmetric G W ∧ Normal G W ∧ CubeInto G W U := by
  constructor
  · rintro ⟨Wt,eW,sub,sym,norm,cube⟩
    let hx := fun x y => top.subsets W Wt x y
    refine ⟨⟨Wt,eW⟩,sub,?_ ,?_ ,?_⟩
    · intro x xW
      exact sym _ _ xW ((inverse_pair_iff G (hx x xW)).mpr rfl)
    · intro g x gC xW
      exact norm _ _ _ _ _ gC xW ((inverse_pair_iff G gC).mpr rfl)
        ((mul_code_iff G gC (hx x xW)).mpr rfl)
        ((mul_code_iff G (product_mem G gC (hx x xW)) (inverse_mem G gC)).mpr rfl)
    · intro x y z xW yW zW
      exact cube _ _ _ _ _ xW yW zW ((mul_code_iff G (hx x xW) (hx y yW)).mpr rfl)
        ((mul_code_iff G (product_mem G (hx x xW) (hx y yW)) (hx z zW)).mpr rfl)
  · rintro ⟨⟨Wt,eW⟩,sub,sym,norm,cube⟩
    let hx := fun x y => top.subsets W Wt x y
    refine ⟨Wt,eW,sub,?_ ,?_ ,?_⟩
    · intro x y xW iy
      exact ((inverse_pair_iff G (hx x xW)).mp iy) ▸ sym x xW
    · intro g x ig z y gC xW iG gx last
      have eqI := (inverse_pair_iff G gC).mp iG
      have eqZ := (mul_code_iff G gC (hx x xW)).mp gx
      subst ig z
      have eq := (mul_code_iff G (product_mem G gC (hx x xW)) (inverse_mem G gC)).mp last
      exact eq ▸ norm g x gC xW
    · intro x y z r s xW yW zW xy rz
      have e := (mul_code_iff G (hx x xW) (hx y yW)).mp xy
      subst r
      have e' := (mul_code_iff G (product_mem G (hx x xW) (hx y yW)) (hx z zW)).mp rz
      exact e' ▸ cube x y z xW yW zW

private def BaseSection (M : ZFCModel.{0}) (R n U : M.obj) : Prop :=
  ∀ y, M.mem y U ↔ M.atPair R y n

private theorem dBaseSection (M : ZFCModel.{0}) (R n U : Nat) :
    M.D (fun s => BaseSection M (s R) (s n) (s U)) := by
  unfold BaseSection
  apply D.every
  exact (D.atom M 0 (U+1)).iff (D.atPair M (R+1) 0 (n+1))

private theorem identity_selector (G : GroupCode M) {t N : M.obj} (h : MetrizableSIN G t)
    (hN : ∀ U, M.mem U N ↔ Neighborhood G t U) :
    ∃ b, M.Map b M.omega N ∧ ∀ U, Neighborhood G t U →
      ∃ n, M.mem n M.omega ∧ M.sub (M.app b n) U := by
  obtain ⟨R,hR⟩ := h.firstCountable G.id G.unit_mem
  let pars := push R (push N (M.env G.carrier))
  let test := fun (s : Nat → M.obj) => BaseSection M (s 2) (s 0) (s 1) ∨
    (s 1 = s 4 ∧ ¬∃ U, M.mem U (s 3) ∧ BaseSection M (s 2) (s 0) U)
  have d : M.D (fun s => BaseSection M (s 5) (s 0) (s 1) ∨
    (s 1 = s 7 ∧ ¬∃ U, M.mem U (s 6) ∧ BaseSection M (s 5) (s 0) U)) := by
    apply D.either (dBaseSection M 5 0 1)
    apply D.both (D.equal M 1 7)
    apply D.neg
    apply D.some
    exact (D.atom M 0 7).both (dBaseSection M 6 1 0)
  obtain ⟨r,code⟩ := M.relate M.omega N pars test d
  change M.Rel M.omega N r (fun n U => BaseSection M R n U ∨
    (U = G.carrier ∧ ¬∃ W, M.mem W N ∧ BaseSection M R n W)) at code
  obtain ⟨b,map,read⟩ := select code (fun n _ => by
    by_cases good : ∃ W, M.mem W N ∧ BaseSection M R n W
    · obtain ⟨W,WN,w⟩ := good
      exact ⟨W,WN,.inl w⟩
    · exact ⟨G.carrier,(hN _).mpr ⟨h.univ,G.unit_mem⟩,.inr ⟨rfl,good⟩⟩)
  refine ⟨b,map,fun U hU => ?_⟩
  obtain ⟨n,W,hn,Wt,eW,sub,sect⟩ := hR U hU.1 hU.2
  have eq : M.app b n = W := by
    rcases read n hn with left|right
    · exact M.laws.ext _ _ fun x => (left x).trans (sect x).symm
    · exact (right.2 ⟨W,(hN W).mpr ⟨Wt,eW⟩,sect⟩).elim
  exact ⟨n,hn,eq.symm ▸ sub⟩

private theorem neighborhood_inter (G : GroupCode M) {t U V : M.obj} (h : GroupTopology G t)
    (hU : Neighborhood G t U) (hV : Neighborhood G t V) :
    ∃ W, Neighborhood G t W ∧ M.sub W U ∧ M.sub W V := by
  obtain ⟨W,code⟩ := M.cut U (M.env V) (fun s => M.mem (s 0) (s 1)) (D.atom M 0 1)
  exact ⟨W,⟨h.inter U V W hU.1 hV.1 code,(code _).mpr ⟨hU.2,hV.2⟩⟩,
    fun x hx => ((code x).mp hx).1,fun x hx => ((code x).mp hx).2⟩

private def Transition (M : ZFCModel.{0}) (A m i e t b x y : M.obj) : Prop :=
  ∃ n U k W B, x = M.ordered n U ∧ y = M.ordered k W ∧ k = M.succ n ∧
    M.atPair b n B ∧ GoodCode M A m i e t U W ∧ M.sub W B

private theorem dTransition (M : ZFCModel.{0}) (A m i e t b x y : Nat) :
    M.D (fun s => Transition M (s A) (s m) (s i) (s e) (s t) (s b) (s x) (s y)) := by
  unfold Transition
  repeat first | apply dGoodCode | apply D.succEq | apply D.orderedEq | apply D.atPair |
                 apply D.sub | apply D.both | apply D.some

private theorem transition_selector (G : GroupCode M) {t N b P : M.obj}
    (h : MetrizableSIN G t) (hN : ∀ U, M.mem U N ↔ Neighborhood G t U)
    (bm : M.Map b M.omega N) (hP : M.Product M.omega N P) :
    ∃ f, M.Map f P P ∧ ∀ n U, M.mem n M.omega → M.mem U N →
      ∃ W, M.mem W N ∧ M.app f (M.ordered n U) = M.ordered (M.succ n) W ∧
        M.sub W (M.app b n) ∧ Neighborhood G t W ∧ M.sub W U ∧
        Symmetric G W ∧ Normal G W ∧ CubeInto G W U := by
  let pars := push G.carrier (push G.mul (push G.inv (push G.id (push t (M.env b)))))
  let T := fun (s : Nat → M.obj) => Transition M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1)
  obtain ⟨r,code⟩ := M.relate P P pars T (dTransition M 5 6 7 8 9 10 0 1)
  change M.Rel P P r (Transition M G.carrier G.mul G.inv G.id t b) at code
  obtain ⟨f,map,run⟩ := select code (fun x hx => by
    obtain ⟨n,U,hn,hU,rfl⟩ := (hP x).mp hx
    obtain ⟨I,hI,iU,iB⟩ := neighborhood_inter G h.toGroupTopology ((hN U).mp hU)
      ((hN _).mp (bm.2 n hn).1)
    obtain ⟨W,hW,wI,sy,no,cu⟩ := normal_symmetric_cube_refinement G h hI
    have good := (good_code_iff G h.toGroupTopology).mpr ⟨hW,fun z hz => iU _ (wI _ hz),sy,no,
      fun x y z hx hy hz => iU _ (cu x y z hx hy hz)⟩
    exact ⟨M.ordered (M.succ n) W,(hP _).mpr ⟨M.succ n,W,M.laws.infinity.1.2 n hn,(hN _).mpr hW,rfl⟩,
      n,U,M.succ n,W,M.app b n,rfl,rfl,rfl,(bm.2 n hn).2,good,fun z hz => iB _ (wI _ hz)⟩)
  refine ⟨f,map,fun n U hn hU => ?_⟩
  obtain ⟨i,V,j,W,B,eq,fx,rfl,nb,good,wB⟩ := run _ ((hP _).mpr ⟨n,U,hn,hU,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj eq
  have eB := map_at bm nb
  obtain ⟨hW,wU,sy,no,cu⟩ := (good_code_iff G h.toGroupTopology).mp good
  exact ⟨W,(hN _).mpr hW,fx,eB.symm ▸ wB,hW,wU,sy,no,cu⟩

private def IndexAt (M : ZFCModel.{0}) (f n U : M.obj) : Prop :=
  ∃ z, z = M.ordered n U ∧ M.atPair f n z

private theorem dIndexAt (M : ZFCModel.{0}) (f n U : Nat) :
    M.D (fun s => IndexAt M (s f) (s n) (s U)) := by
  unfold IndexAt
  apply D.some
  exact (D.orderedEq M 0 (n+1) (U+1)).both (D.atPair M (f+1) (n+1) 0)

private theorem index_iff (f n U : M.obj) :
    IndexAt M f n U ↔ M.atPair f n (M.ordered n U) :=
  ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩

structure NormalCubeBasis (G : GroupCode M) (t f : M.obj) : Prop where
  map : M.Map f M.omega t
  identity : ∀ n, M.mem n M.omega → M.mem G.id (M.app f n)
  symmetric : ∀ n, M.mem n M.omega → Symmetric G (M.app f n)
  normal : ∀ n, M.mem n M.omega → Normal G (M.app f n)
  next : ∀ n, M.mem n M.omega →
    M.sub (M.app f (M.succ n)) (M.app f n) ∧ CubeInto G (M.app f (M.succ n)) (M.app f n)
  cofinal : ∀ U, Neighborhood G t U → ∃ n, M.mem n M.omega ∧ M.sub (M.app f n) U

/-- One genuine internal omega-indexed map of cofinal cube-shrinking
symmetric invariant neighborhoods. All recursion and choices use
actual model objects, not an external sequence of neighborhoods. -/
theorem normal_cube_basis (G : GroupCode M) (t : M.obj) (h : MetrizableSIN G t) :
    ∃ f, NormalCubeBasis G t f := by
  obtain ⟨N,read⟩ := M.cut t (M.env G.id) (fun s => M.mem (s 1) (s 0)) (D.atom M 1 0)
  have hN (U) : M.mem U N ↔ Neighborhood G t U := read U
  obtain ⟨base,baseMap,baseCof⟩ := identity_selector G h hN
  obtain ⟨P,hP⟩ := M.cartesian M.omega N
  obtain ⟨step,stepMap,stepSpec⟩ := transition_selector G h hN baseMap hP
  let zero := M.ordered M.empty G.carrier
  have zw : M.mem zero P := (hP _).mpr ⟨M.empty,G.carrier,M.laws.infinity.1.1,
    (hN _).mpr ⟨h.univ,G.unit_mem⟩,rfl⟩
  obtain ⟨run,runMap,runs⟩ := M.iterate stepMap zw
  have stepAt {n U} (hn : M.mem n M.omega) (hU : M.mem U N) (atN : IndexAt M run n U) :
      ∃ W, M.mem W N ∧ IndexAt M run (M.succ n) W ∧ M.sub W (M.app base n) ∧
        Symmetric G W ∧ Normal G W ∧ M.sub W U ∧ CubeInto G W U := by
    have dom : M.mem (M.ordered n U) P := (hP _).mpr ⟨n,U,hn,hU,rfl⟩
    obtain ⟨W,WN,eq,sub,_,wU,sy,no,cu⟩ := stepSpec n U hn hU
    have actual := runs.2 n _ _ _ ((index_iff _ _ _).mp atN) ((stepMap.2 _ dom).2) rfl
    exact ⟨W,WN,(index_iff _ _ _).mpr (eq ▸ actual),sub,sy,no,wU,cu⟩
  have all (n) (hn : M.mem n M.omega) : ∃ U, M.mem U N ∧ IndexAt M run n U := by
    refine M.induct (push N (M.env run))
      (fun s => ∃ U, M.mem U (s 1) ∧ IndexAt M (s 2) (s 0) U)
      (D.some ((D.atom M 0 2).both (dIndexAt M 3 1 0))) ?_ ?_ n hn
    · exact ⟨G.carrier,(hN _).mpr ⟨h.univ,G.unit_mem⟩,(index_iff _ _ _).mpr runs.1⟩
    · rintro n hn ⟨U,UN,p⟩
      obtain ⟨W,WN,q,_⟩ := stepAt hn UN p
      exact ⟨W,WN,q⟩
  obtain ⟨r,hr⟩ := M.relate M.omega N (M.env run) (fun s => IndexAt M (s 2) (s 0) (s 1))
    (dIndexAt M 5 0 1)
  obtain ⟨b,map,rows⟩ := select hr all
  have memN (n) (hn : M.mem n M.omega) := (map.2 n hn).1
  have unq (n U W) (p : IndexAt M run n U) (q : IndexAt M run n W) : U = W := by
    have eq := (map_at runMap ((index_iff _ _ _).mp p)).symm.trans
      (map_at runMap ((index_iff _ _ _).mp q))
    exact (ordered_inj eq).2
  have init : M.app b M.empty = G.carrier :=
    unq _ _ _ (rows _ M.laws.infinity.1.1) ((index_iff _ _ _).mpr runs.1)
  have next (n) (hn : M.mem n M.omega) :
      M.sub (M.app b (M.succ n)) (M.app base n) ∧
      Symmetric G (M.app b (M.succ n)) ∧ Normal G (M.app b (M.succ n)) ∧
      M.sub (M.app b (M.succ n)) (M.app b n) ∧ CubeInto G (M.app b (M.succ n)) (M.app b n) := by
    obtain ⟨W,_,p,good⟩ := stepAt hn (memN n hn) (rows n hn)
    have e : W = M.app b (M.succ n) := unq _ _ _ p (rows _ (M.laws.infinity.1.2 n hn))
    rw [← e]
    exact good
  refine ⟨b,⟨map.1,fun n hn => ⟨((hN _).mp (memN n hn)).1,(map.2 n hn).2⟩⟩,
    fun n hn => ((hN _).mp (memN n hn)).2,?_ ,?_ ,?_ ,?_⟩
  · intro n hn
    rcases M.pred n hn with rfl|⟨k,hk,rfl⟩
    · rw [init]
      exact fun x hx => inverse_mem G hx
    · exact (next k hk).2.1
  · intro n hn
    rcases M.pred n hn with rfl|⟨k,hk,rfl⟩
    · rw [init]
      exact fun g x hg hx => product_mem G (product_mem G hg hx) (inverse_mem G hg)
    · exact (next k hk).2.2.1
  · intro n hn
    exact (next n hn).2.2.2
  · intro U hU
    obtain ⟨n,hn,sub⟩ := baseCof U hU
    exact ⟨M.succ n,M.laws.infinity.1.2 n hn,fun x hx => sub x ((next n hn).1 x hx)⟩

end IU16410.SINMetric

#print axioms IU16410.SINMetric.normal_cube_basis
