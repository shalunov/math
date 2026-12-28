import IU4102FrozenOrigin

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
open IU4101WholeRosterCutoff IU4101SafeRungCutoff IU4101ExtractOldPaths
open IU4101FreezeRoster IU4101ContinuationSeparation IU4101LimitMarkerDigits IU4101PathCutoff
open IU4101LimitSlotBorel IU4101FreeSlotAction
open IU4101DistinctRows IU4101ProjectedRoster IU4101ContinuationRoster IU4101LateSlotsFresh
open IU4101RungSpacing IU4101DistinctOldMatches IU4101OrderedNumericWords
variable {c u₀ u₁ p₀' p₁' q₀' q₁' : N M} {F : Layout s} {g : Start s}

abbrev continued (s : Setting M) (X Y : M.obj) (w u c n : N M) :=
  IU4101ContinuationRoster.run s.P s.L s.W (rankRows s.P w)
    (Out s.P X w false) (Out s.P Y w true) (constantLength n) u (S c) (len s.P w)

abbrev StartRoster (s : Setting M) (X Y₀ Y : M.obj) (w c : N M) :=
  Roster s.P s.L s.W (rankRows s.P w) (Out s.P X w false) (Out s.P Y w true)
    (early s X Y₀ w (S c)) (S c) (len s.P w)

theorem oldPoint (s : Setting M) (sh : Shape s w) {j : N M} (hj : j < len s.P w) :
    ∃ r m l, Meets w (cp r m) (cp r l) ∧ IU4102.lim (rank s.P.I r) ∧
      distinctPair s.P w j = cp (cp r m) (cp r l) := by
  obtain ⟨a,ah,e,_,_⟩ := projection s.P w hj
  obtain ⟨hit,li⟩ := limit_match_reads s.P w ah
  let p := lo (pairAt s.P w a)
  let q := hi (pairAt s.P w a)
  have left : cp (lo p) (hi p) = p := IU4101DenseMixed.pair_split p
  have right : cp (lo p) (hi q) = q := by
    rw [show lo p = lo q from sh.1.2.1 _ _ hit,IU4101DenseMixed.pair_split]
  refine ⟨lo p,hi p,hi q,by rw [left,right]; exact hit,li,?_⟩
  rw [left,right,← e]
  exact (IU4101DenseMixed.pair_split _).symm

theorem CutSide.lateRank (cu : CutSide F X Y₀ w c) (sh : Shape s w)
    {j : N M} (hj : j < len s.P w) (cd : S c ≤ d) :
    LateRank F w (S c) (rank s.P.I (rungIndex s.P s.L (ranked (rankRows s.P w) j) d)) := by
  obtain ⟨r,m,l,hit,li,e⟩ := oldPoint s sh hj
  have ar : active s.P r := by simpa only [lo_cp] using sh.2.2 _ _ hit
  have le := ll (le_of_lt (next _)) cd
  simp only [rank_read s.P w hj,e,lo_cp]
  refine ⟨⟨d,cd,rungDepth s ar li d⟩,?_,?_⟩
  · rintro _ _ ⟨x,hx,eq⟩
    obtain ⟨a,ha,_,ra,_⟩ := projection s.P w hj
    have u := cu.safe x a d (by rwa [touchedRanks,lo_tab]) ha le
    simpa only [touched_read w hx,eq,ra,rank_read s.P w hj,e,lo_cp] using u
  have ord := IU4103.ordMember s.trees.height (active_mem ar)
  rcases IU4103.compareOrd s.P.H ord (IU4103.ordMember s.trees.height F.ka) with low|high
  · obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
    obtain ⟨mem,_,eq⟩ := rung_actual s.trees.height s.trees.ladders diag ar li d
    rw [eq]
    have lift (i) (hi : M.mem i (rank s.P.I r)) : M.mem i F.k :=
      low.elim (fun lt => (IU4103.ordMember s.trees.height F.ka).1 _ lt _ hi) (fun eq => eq ▸ hi)
    exact .inl ⟨lift _ mem,fun _ h => lift _ (succStaysInLimit s.P.H ord li mem h)⟩
  exact .inr (cu.late _ _ _ ⟨_,hit⟩ li high le)

theorem continuedEntry (cu : CutSide F X Y₀ w c) (sh : Shape s w)
    (hit : Meets (continued s X Y w u₀ c n) p₀' q₀') :
    Meets u₀ p₀' q₀' ∨ (LateRank F w (S c) (rank s.P.I (lo p₀')) ∧
      ∃ r m l d, Meets w (cp r m) (cp r l) ∧ IU4102.lim (rank s.P.I r) ∧ S c ≤ d ∧
        slot s.P s.L s.W r (rawPath (rank s.P.I r) X m) d = p₀' ∧
        slot s.P s.L s.W r (rawPath (rank s.P.I r) Y l) d = q₀') := by
  rcases (run_membership _ _ _ _ _ _ _ _ _ _ _ _).mp hit with old|⟨j,t,hj,_,e,b⟩
  · exact .inl old
  obtain ⟨r,m,l,pt,li,eq⟩ := oldPoint s sh hj
  refine .inr ⟨?_,r,m,l,plus (S c) t,pt,li,leP _ _,?_⟩
  · rw [← e,slot,lo_cp]
    exact cu.lateRank sh hj (leP _ _)
  simpa only [Out,rank_read s.P w hj,path_read s.P X w false hj,path_read s.P Y w true hj,
    eq,lo_cp,hi_cp,ite_true,Bool.false_eq_true,ite_false] using And.intro e b

end IU4102Physical
