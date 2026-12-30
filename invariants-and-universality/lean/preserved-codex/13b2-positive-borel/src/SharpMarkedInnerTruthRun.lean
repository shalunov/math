import SharpMarkedInnerTruthPrefix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop}

theorem sharp_inner_original_truth_run (Z : SharpActualInnerZF V I)
    (φ : Formula) (p q : V.obj) (code : ∀ x, φ.holds V.mem (push x (push p (V.env q))) ↔ I x)
    {D A L R Q H f u : V.obj} (dc : I D) (ac : I A) (lc : I L) (rc : I R)
    (qc : I Q) (hc : I H)
    (bounded : ∀ i j, V.mem i D → (V.atPair L i j ∨ V.atPair R i j ∨ V.atPair H i j) → V.mem j D)
    (hf : V.Map f (V.power D) (V.power D)) (hu : V.Map u V.omega (V.power D))
    (hr : V.Runs f u V.empty)
    (hstep : ∀ P, V.mem P (V.power D) → ∀ i,
      V.mem i (V.app f P) ↔ V.mem i D ∧ sharpTruthStep V A L R Q H P i) : I u := by
  have oc := Z.ordinals _ V.omega_ord
  obtain ⟨W,wc,rw⟩ := Z.power D dc
  have values (i : V.obj) (io : V.mem i V.omega) : V.mem (V.app u i) W :=
    (rw _).mpr ⟨sharp_inner_original_truth_iterates Z φ p q code dc ac lc rc qc hc bounded hf hu hr hstep i io,
      (V.laws.power_spec _ _).mp (hu.2 _ io).1⟩
  have unique (n F : V.obj) (no : V.mem n V.omega)
      (fp : sharpRunPrefix V F n W D A L R Q H) :
      ∀ i v, V.mem i n → (V.atPair F i v ↔ V.atPair u i v) := by
    obtain ⟨fm,f0,fs⟩ := fp
    let diff := fun i => ∃ a b, V.atPair F i a ∧ V.atPair u i b ∧ a ≠ b
    obtain ⟨Bad,rBad⟩ := V.cut n (push F (V.env u))
      (fun s => ∃ a b, V.atPair (s 1) (s 0) a ∧ V.atPair (s 2) (s 0) b ∧ a ≠ b)
      (ZFCModel.D.some (ZFCModel.D.some ((ZFCModel.D.atPair V 3 2 1).both
        ((ZFCModel.D.atPair V 4 2 0).both (ZFCModel.D.equal V 1 0).neg))))
    change ∀ i, V.mem i Bad ↔ V.mem i n ∧ diff i at rBad
    have ni (i : V.obj) (in' : V.mem i n) := V.omega_ord.1 _ no _ in'
    have eq (i : V.obj) (in' : V.mem i n) : V.app F i = V.app u i := by
      by_contra ne
      have ib := (rBad i).mpr ⟨in',_,_,(fm.2 _ in').2,(hu.2 _ (ni _ in')).2,ne⟩
      obtain ⟨j,jb,min⟩ := V.laws.foundation Bad (nonempty_set ib)
      obtain ⟨jn,a,b,af,bu,ab⟩ := (rBad j).mp jb
      have jo := ni j jn
      have ev : V.app F j ≠ V.app u j := by rwa [map_at fm af,map_at hu bu]
      apply ev
      rcases V.pred j jo with rfl|⟨k,ko,rfl⟩
      · exact (map_at fm (f0 jn)).trans (map_at hu hr.1).symm
      · have kj := (V.mem_succ k k).mpr (.inr rfl)
        have kn := (ord_mem V.omega_ord no).1 _ jn _ kj
        have ke : V.app F k = V.app u k := Classical.byContradiction fun fail =>
          min k kj ((rBad k).mpr ⟨kn,_,_,(fm.2 _ kn).2,(hu.2 _ ko).2,fail⟩)
        have sF := (rw _).mp (fm.2 _ jn).1
        have sU := (V.laws.power_spec _ _).mp (hu.2 _ jo).1
        apply V.laws.ext
        intro z
        by_cases zd : V.mem z D
        · exact (fs k (V.succ k) _ _ kn jn rfl (fm.2 _ kn).2 (fm.2 _ jn).2 z zd).trans
            (by rw [ke,V.run_eval hf hu hr _ ko,hstep _ (hu.2 _ ko).1]; exact ⟨fun h => ⟨zd,h⟩,And.right⟩)
        · exact ⟨fun h => (zd (sF.2 _ h)).elim,fun h => (zd (sU _ h)).elim⟩
    intro i v in'
    exact ⟨fun e => ((map_at fm e).symm.trans (eq i in')).symm ▸ (hu.2 _ (ni _ in')).2,
      fun e => ((eq i in').trans (map_at hu e)).symm ▸ (fm.2 _ in').2⟩
  have prefixAt (n : V.obj) (no : V.mem n V.omega) :
      ∃ F, I F ∧ sharpRunPrefix V F n W D A L R Q H := by
    obtain ⟨F,rr⟩ := V.relate n W (V.env u) (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
    change V.Rel n W F (fun i j => V.atPair u i j) at rr
    have ni (i : V.obj) (in' : V.mem i n) := V.omega_ord.1 _ no _ in'
    obtain ⟨fm,rd⟩ := rr.map (fun i ni' => ⟨_,values i (ni i ni'),(hu.2 _ (ni i ni')).2,
      fun y _ e => (map_at hu e).symm⟩)
    have val (i v : V.obj) (e : V.atPair F i v) : V.atPair u i v :=
      (rr.2 _ _ (pair_domain fm e).1 (pair_domain fm e).2).mp e
    have fc := sharp_actual_inner_finite_maps V I Z φ p q W code n no F fm
      (fun i y h => (rw _).mp (pair_domain fm h).2 |>.1)
    refine ⟨F,fc,fm,fun z => (rr.2 _ _ z (map_at hu hr.1 ▸ values V.empty V.laws.infinity.1.1)).mpr hr.1,?_⟩
    intro i j P T ni' nj e ip jt z zd
    have eP := map_at hu (val _ _ ip)
    have eT := map_at hu (val _ _ jt)
    subst P T j
    rw [V.run_eval hf hu hr _ (ni i ni'),hstep _ (hu.2 _ (ni i ni')).1]
    exact ⟨And.right,fun hx => ⟨zd,hx⟩⟩
  let w := sharpRunParams V W D A L R Q H
  have wI (i : Nat) : I (w i) := by
    rcases i with _|_|_|_|_|_|_|i
    · exact wc
    · exact dc
    · exact ac
    · exact lc
    · exact rc
    · exact qc
    · exact hc
    · exact Z.zero
  have interpret (n F : V.obj) (nc : I n) (fc : I F) :
      sharpClassSat V.mem I (push F (push n w)) sharpBRunPrefix.compile ↔
        sharpRunPrefix V F n W D A L R Q H :=
    (sharpBRunPrefix.absolute I Z.transitive _ (fun i => by
      rcases i with _|_|i
      · exact fc
      · exact nc
      · exact wI i)).trans (sharp_brun_prefix_sat bounded)
  have funn (x y z : V.obj) (xo : V.mem x V.omega) (yc : I y) (zc : I z)
      (hy : sharpClassSat V.mem I (push y (push x w)) sharpBRunPrefix.compile)
      (hz : sharpClassSat V.mem I (push z (push x w)) sharpBRunPrefix.compile) : y = z := by
    have xc := Z.ordinals _ (ord_mem V.omega_ord xo)
    have r1 := (interpret x y xc yc).mp hy
    have r2 := (interpret x z xc zc).mp hz
    apply V.laws.ext
    intro a
    constructor
    · intro h
      obtain ⟨i,ix,rfl⟩ := r1.1.1 _ h
      exact (unique x z xo r2 i _ ix).mpr ((unique x y xo r1 i _ ix).mp h)
    · intro h
      obtain ⟨i,ix,rfl⟩ := r2.1.1 _ h
      exact (unique x y xo r1 i _ ix).mpr ((unique x z xo r2 i _ ix).mp h)
  obtain ⟨B,bc,rb⟩ := Z.repl V.omega oc w wI sharpBRunPrefix.compile funn
  have eq : V.sUnion B = u := V.laws.ext _ _ fun t => by
    rw [V.laws.union_spec]
    constructor
    · rintro ⟨F,fb,tf⟩
      obtain ⟨fc,n,no,h⟩ := (rb F).mp fb
      have fp := (interpret n F (Z.ordinals _ (ord_mem V.omega_ord no)) fc).mp h
      obtain ⟨i,ni,rfl⟩ := fp.1.1 _ tf
      exact (unique n F no fp i _ ni).mp tf
    · intro h
      obtain ⟨i,io,rfl⟩ := hu.1 _ h
      have niso := V.laws.infinity.1.2 _ io
      have ni := (V.mem_succ i i).mpr (.inr rfl)
      obtain ⟨F,fc,fp⟩ := prefixAt (V.succ i) niso
      have fb := (rb F).mpr ⟨fc,_,niso,(interpret _ _ (Z.ordinals _ (ord_mem V.omega_ord niso)) fc).mpr fp⟩
      exact ⟨F,fb,(unique (V.succ i) F niso fp i _ ni).mpr h⟩
  exact eq ▸ Z.union B bc

end IU13B2.Dyadic.InternalTree.Loom
