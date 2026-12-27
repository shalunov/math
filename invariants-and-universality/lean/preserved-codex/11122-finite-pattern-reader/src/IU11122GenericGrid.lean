import IU11122CutLimit
set_option maxHeartbeats 8500000
set_option maxRecDepth 3400
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

section
variable {R : Forcing.Order V.toSets} (P : Presentation R) {G : Set V.obj}
    (gen : Generic R G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

theorem carry_dyadic (dy : Dyadic V d) : Dyadic 𝓔 (ι d) := by
  refine ⟨check_map P gen dy.map,?_,?_⟩
  · change (𝓔).app (ι d) (ι V.empty) = _
    rw [check_app P gen dy.map V.laws.infinity.1.1,dy.first]
    exact old_succ P gen _
  intro n hn
  obtain ⟨i,hi,rfl⟩ := (old_members P gen V.omega _).mp hn
  have eq : (𝓔).succ (ι i) = ι (V.succ i) := (old_succ P gen i).symm
  rw [eq,check_app P gen dy.map hi,check_app P gen dy.map (V.laws.infinity.1.2 _ hi)]
  let a : N V := dy.width ⟨i,hi⟩
  apply (add_iff (A := carry P gen a) (B := carry P gen a)).mpr
  rw [← carry_add]
  exact congrArg ι ((add_iff (A := a) (B := a)).mp (dy.dbl i hi))

theorem carry_positive_width (dy : Dyadic V d) (n) (hn : (𝓔).mem n (𝓔).omega) :
    (𝓔).mem (𝓔).empty ((𝓔).app (ι d) n) :=
  N.lt.mp ((carry_dyadic P gen dy).pos ⟨n,hn⟩)
end

variable {U H τ eMap : V.obj}
variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

theorem decided_sample (F : (𝓔).obj) (bits : ArrayRead fair P gen F)
    (fin : FiniteSubset V.toSets u j) (hl : l ∈ G) (me : V.mem e b) :
    ∃ z, V.mem z l ∧ V.mem z x ∧ (V.mem z e ↔ e ∈ G) ∧
      ∀ i, V.mem i u → (𝓔).app F (ι i) = ι (V.app z i) := by
  have pr := fair.2.2.2.1
  have ml : V.mem l b := (show Positive V.toSets b μ l from gen.valid _ hl).1
  by_cases yes : e ∈ G
  · obtain ⟨w,iw⟩ := intersection V.laws l e
    obtain ⟨z,hz,mz,read⟩ := sample fair P gen F bits fin
      ((filter_cap V.laws pr gen ml me iw).mpr ⟨hl,yes⟩)
    obtain ⟨zl,ze⟩ := (iw z).mp hz
    exact ⟨z,zl,mz,iff_of_true ze yes,read⟩
  obtain ⟨v,dv⟩ := difference V.laws x e
  have mv := pr.1.2.2.1 _ _ _ pr.1.2.1 me dv
  obtain ⟨w,iw⟩ := intersection V.laws l v
  obtain ⟨z,hz,mz,read⟩ := sample fair P gen F bits fin
    ((filter_cap V.laws pr gen ml mv iw).mpr
      ⟨hl,(filter_complement V.laws pr gen me dv).mpr yes⟩)
  obtain ⟨zl,zv⟩ := (iw z).mp hz
  exact ⟨z,zl,mz,iff_of_false ((dv z).mp zv).2 yes,read⟩

theorem faithful_tests (sj : V.sub s j) (ay : Algebra V s y c)
    (mr : Meas V.toSets x b y c r) (rr : Restricts V x s r)
    (mq : V.Map q V.omega o) (mh : V.Map h V.omega c) (me : V.Map eMap V.omega b)
    (pre : ∀ i, V.mem i V.omega → Pre V.toSets x r (V.app h i) (V.app eMap i))
    (read : ∀ i, V.mem i V.omega →
      (V.app eMap i ∈ G ↔ (𝓔).mem (ι (V.app q i)) (gen.name τ)))
    (tab : Tables V s y c ν q h d f U H) (F : (𝓔).obj) (bits : ArrayRead fair P gen F)
    (hl : l ∈ G) (hn : V.mem n V.omega)
    (off : ∀ z, V.mem z l → ¬ V.mem (V.app r z) (V.app f n)) :
    ∀ i : N 𝓔, 0 < i → i < carry P gen (tab.dy.width ⟨n,hn⟩) →
      (Hit 𝓔 F (ι (V.app U n)) (ι (V.app H n)) i.val ↔
        (𝓔).mem (frac i (carry P gen (tab.dy.width ⟨n,hn⟩))) (gen.name τ)) := by
  intro i ip lt
  obtain ⟨a,rfl⟩ := carry_all P gen i
  have ap := (carry_lt P gen (A := 0)).mp ip
  have an := N.lt.mp ((carry_lt P gen).mp lt)
  obtain ⟨mt,tests⟩ := tab.row n hn
  obtain ⟨e,te,co,zero|cell⟩ := tests a.val an
  · exact (N.pos.mp ap zero.1).elim
  obtain ⟨_,v,w,z,hv,eq,qv,hw,close⟩ := cell
  subst z
  have fin := tab.finite n hn
  have fj : FiniteSubset V.toSets (V.app U n) j := ⟨fun i hi => sj i (fin.1 i hi),fin.2⟩
  obtain ⟨z,zl,zx,decide,matchBits⟩ := decided_sample fair P gen F bits fj hl (me.2 v hv).1
  have bits' (i) (hi : V.mem i (V.app U n)) :
      (𝓔).app F (ι i) = ι (V.app (V.app r z) i) :=
    (matchBits i hi).trans (congrArg ι (rr z zx i (fin.1 i hi)).symm)
  have hit := hit_sample fair P gen F bits ay sj fin.1 mt te co (mr.1.2 _ zx).1 bits'
  have source := (pre v hv z).trans (and_iff_right zx)
  have eqh := map_at mh hw
  subst w
  have h := hit.trans ((close _ (off _ zl)).symm.trans
    (source.symm.trans (decide.trans (read v hv))))
  rw [map_at mq qv] at h
  rw [← carry_frac]
  exact h

theorem generic_grid (sj : V.sub s j) (ay : Algebra V s y c)
    (py : Probability V.toSets y c ν) (mr : Meas V.toSets x b y c r)
    (rr : Restricts V x s r) (law : PushLaw V x b μ c r ν)
    (mq : V.Map q V.omega o) (mh : V.Map h V.omega c) (me : V.Map eMap V.omega b)
    (pre : ∀ i, V.mem i V.omega → Pre V.toSets x r (V.app h i) (V.app eMap i))
    (read : ∀ i, V.mem i V.omega →
      (V.app eMap i ∈ G ↔ (𝓔).mem (ι (V.app q i)) (gen.name τ)))
    (tab : Tables V s y c ν q h d f U H) (F : (𝓔).obj) (bits : ArrayRead fair P gen F)
    {W : (𝓔).obj} (val : Eval 𝓔 F (ι d) (ι U) (ι H) W)
    (norm : Normalized 𝓔 (gen.name τ)) : GridRead 𝓔 W (gen.name τ) (ι d) := by
  have alg : Algebra V j x b := ⟨fair.2.1,fair.2.2.1⟩
  obtain ⟨i,l,hi,hl,_,off⟩ := generic_eventually alg fair.2.2.2.1 ay py mr law
    tab.errors tab.dy tab.bound gen
  refine ⟨ι i,(old_iff P gen _ _).mpr hi,?_⟩
  intro v hv ni
  obtain ⟨n,hn,rfl⟩ := (old_members P gen V.omega _).mp hv
  have nf := mt (old_iff P gen n i).mpr ni
  have test := faithful_tests fair P gen sj ay mr rr mq mh me pre read tab F bits hl hn
    (fun z h => off z h n hn nf)
  let M := carry P gen (tab.dy.width ⟨n,hn⟩)
  have mp : 0 < M := carry_pos P gen (tab.dy.pos _)
  have rd := round_grid norm mp test
  obtain ⟨a,ra,wa,_⟩ := val.2 _ hv
  obtain ⟨_,mH⟩ := tab.graphs
  rw [check_app P gen tab.supports hn,check_app P gen mH hn,
    check_app P gen tab.dy.map hn] at ra
  have eq := round_unique M.num ra rd
  refine ⟨a,?_,wa⟩
  rw [eq,check_app P gen tab.dy.map hn]
  exact idx_spec norm.1 mp

end
end IU11122
