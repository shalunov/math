import IU4102SplitCandidate

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FiniteBasis IU4101SignedBasis IU4101SingleMatching
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101MatchingCertificate
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ClosedShapeCode
open IU4101NumericBorel IU4101CoreRequestSequence IU4101SignedDemandRoster IU4101SortedDemandClosure IU4101Fusion IU4101Lock IU4102.Native Classical
noncomputable section
namespace IU4102Physical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
open IU4101LimitActualPath IU4101FrozenAncestors IU4101ClosedPathFreeze IU4101ContinuationDenseLean
open IU4101PhysicalFreeze IU4101TwoSortStage IU4101LimitLocation
open IU4102PreparedSplit IU4101CanonicalRawPoint IU4101Chart IU4101LookupPoolAlignment
variable {s : Setting M} {R T a b A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable {θ F₀ t' u' v' h' S' J D p f B : M.obj}
variable {n₀ n₁ w₀ w₁ : N M}
variable {l' m' b₀ b₁ : N M}

open IU4101MovedCoordinate IU4101LimitMarkerDigits

theorem cellTest (target : ∀ x, IU4102.rel Y k a x ↔ IU4102.rel Z k b x) (n u : M.obj) :
    RawTest Y k a n u ↔ RawTest Z k b n u := by
  constructor
  · rintro ⟨f,c,yf,fc,test⟩
    obtain ⟨g,zg,gc⟩ := (target c).mp ⟨f,yf,fc⟩
    exact ⟨g,c,zg,gc,test⟩
  rintro ⟨g,c,zg,gc,test⟩
  obtain ⟨f,yf,fc⟩ := (target c).mpr ⟨g,zg,gc⟩
  exact ⟨f,c,yf,fc,test⟩

theorem sharedPath (hy : M.mem Y s.P.X) (hz : M.mem Z s.P.X) (ar : active s.P r)
    (target : ∀ x, IU4102.rel Y (rank s.P.I r) l.v x ↔ IU4102.rel Z (rank s.P.I r) l'.v x) :
    rawPath (rank s.P.I r) Y l = rawPath (rank s.P.I r) Z l' := by
  have one := (s.P.raw _).mp hy
  have two := (s.P.raw _).mp hz
  obtain ⟨c,f,yf,fc⟩ := one.cellAt (active_mem ar) l.ok
  obtain ⟨g,zg,gc⟩ := (target c).mp ⟨f,yf,fc⟩
  rw [rawPath,rawPath,read_old one.family yf,read_old two.family zg,
    read_old (one.roster yf) fc,read_old (two.roster zg) gc]

theorem rungBelow (s : Setting M) (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    (x : M.obj) (d : N M) :
    M.mem (rank s.P.I (lo (slot s.P s.L s.W r x d))) (rank s.P.I r) := by
  rw [slot,lo_cp]
  exact ladderRankBelow s.trees.ladders (rung_info s ar li d).2

theorem pairedRungs (hy : M.mem Y s.P.X) (hz : M.mem Z s.P.X) (ar : active s.P r)
    (target : ∀ x, IU4102.rel Y (rank s.P.I r) l.v x ↔ IU4102.rel Z (rank s.P.I r) l'.v x)
    (same : ∀ q : N M, M.mem (rank s.P.I (lo q)) (rank s.P.I r) → (TargetUsed w q ↔ TargetUsed v q))
    (rs : Rungs s.P s.L s.W Y n w r l) :
    Rungs s.P s.L s.W Z n v r l' := by
  intro li d dn
  rw [← sharedPath hy hz ar target]
  exact (same _ (rungBelow s ar li _ _)).mp (rs li d dn)

private theorem moveRung (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    (mx : Move s R D₀ Y₀) (ma : IU4102.rel R (rank s.P.I r) m.v a)
    (ac : IU4102.rel Y₀ (rank s.P.I r) a x) (d : N M) :
    let src := slot s.P s.L s.W r (rawPath (rank s.P.I r) D₀ m) d
    IU4102.rel R (rank s.P.I (lo src)) (hi src).v (hi (slot s.P s.L s.W r x d)).v := by
  obtain ⟨f,g,p,q,df,dg,fp,gq,cell⟩ := moved_entry_actual (P:=s.P) mx.per
    ((s.P.raw _).mpr mx.source) ((s.P.raw _).mpr mx.target) mx.acts ma
  obtain ⟨g',dg',g'x⟩ := ac
  obtain rfl := IU4103.unique mx.target.family dg dg'
  obtain rfl := IU4103.unique (mx.target.roster dg) gq g'x
  have moved : MovedPath M.omega s.L s.W R (rank s.P.I r) p q := by
    rcases cell with zz|⟨j,ji,_⟩|mv
    · exact (li.1 zz.1).elim
    · exact (li.2 ⟨_,ji⟩).elim
    exact mv.2
  dsimp only [rawPath]
  rw [read_old mx.source.family df,read_old (mx.source.roster df) fp]
  exact slot_moves s.trees mx.per ar li (IU4103.typed (mx.source.limit _ _ df li) fp).2 moved d

theorem transferRight (hy : M.mem Y s.P.X) (hz : M.mem Z s.P.X)
    (sh : Shape s w) (sv : Shape s v) (hw : Holds s R w) (hv : Holds s T v)
    (ar : active s.P r) (mx : Move s R D₀ Y₀) (mz : Move s T D₁ Y₁)
    (ma : IU4102.rel R (rank s.P.I r) m.v a) (ma' : IU4102.rel T (rank s.P.I r) m'.v b)
    (shared : ∀ x, IU4102.rel Y₀ (rank s.P.I r) a x ↔ IU4102.rel Y₁ (rank s.P.I r) b x)
    (target : ∀ x, IU4102.rel Y (rank s.P.I r) l.v x ↔ IU4102.rel Z (rank s.P.I r) l'.v x)
    (same : ∀ q : N M, M.mem (rank s.P.I (lo q)) (rank s.P.I r) → (TargetUsed w q ↔ TargetUsed v q))
    (fresh : ¬ SourceUsed v (cp r m')) (fit : FitsAt s.P s.L s.W D₀ Y n w r m l)
    (up : UpFit s D₁ Z v r m' l') : FitsAt s.P s.L s.W D₁ Z n v r m' l' := by
  have a₀ := (s.P.raw _).mpr mx.source
  have x₀ := (s.P.raw _).mpr mx.target
  have a₁ := (s.P.raw _).mpr mz.source
  have x₁ := (s.P.raw _).mpr mz.target
  refine ⟨fresh,?_,up,?_,?_⟩
  · intro p q pq pk
    have eq := sv.1.2.1 _ _ pq
    have qr := IU4103.succMem pk
    rw [eq] at qr
    obtain ⟨u,uq⟩ := (same q qr).mpr ⟨_,pq⟩
    have sameRank := (sh.1.2.1 _ _ uq).trans eq.symm
    have uk : IU4102.succ (rank s.P.I (lo u)) (rank s.P.I r) := sameRank.symm ▸ pk
    rw [← successor_test_iff mz.per a₁ x₁ mz.acts ma' pk (splitHold sv hv pq rfl),
      ← cellTest shared,successor_test_iff mx.per a₀ x₀ mx.acts ma uk (splitHold sh hw uq rfl),
      fit.down _ _ uq uk,cellTest target]
  · intro zr d dn u
    rw [← bottom_test_iff mz.per a₁ x₁ mz.acts ma' zr,← cellTest shared,
      bottom_test_iff mx.per a₀ x₀ mx.acts ma zr,fit.bottom zr d dn,cellTest target]
  intro li d dn
  let f' := rawPath (rank s.P.I r) D₁ m'
  let t := rawPath (rank s.P.I r) Y l
  obtain ⟨c,ac⟩ := mx.target.cellAt (active_mem ar) (mx.per.types ma).2.2
  have hit := fit.path li d dn
  have moved := moveRung ar li mx ma ac d
  have moved' := moveRung ar li mz ma' ((shared c).mp ac) d
  have eq := mx.per.single moved (splitHold sh hw hit rfl)
  rw [← sharedPath hy hz ar target]
  exact force_pair mz.per sv hv (active_slot s.trees ar li f' d) (by simp only [slot,lo_cp])
    (eq ▸ moved') ((same _ (rungBelow s ar li t d)).mp ⟨_,hit⟩)

#print axioms pairedRungs
#print axioms transferRight
end IU4102Physical
