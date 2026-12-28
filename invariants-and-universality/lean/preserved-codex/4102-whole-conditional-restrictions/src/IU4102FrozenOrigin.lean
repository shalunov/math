import IU4102LateRanks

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

def Frozen (F : Layout s) (w c u : N M) :=
  ∀ p q, Meets u p q → Meets w p q ∨ EarlyRank s c (rank s.P.I (lo p)) ∨ rank s.P.I (lo p) = F.i

theorem rungDepth (s : Setting M) (ar : active s.P r) (li : IU4102.lim (rank s.P.I r)) (d : N M) :
    AtDepth s (rank s.P.I (rungIndex s.P s.L r d)) d := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  obtain ⟨i,ir⟩ := (s.trees.spaced.omegaSlots _ (active_mem ar) li d.v).mpr d.ok
  have rankEq := (rung_actual s.trees.height s.trees.ladders diag ar li d).2.2
  exact ⟨_,active_mem ar,(rankEq.trans (rung_read s.trees.ladders ir)).symm ▸ ir⟩

theorem usedEarly (sh : Shape s w) (hit : TargetUsed (early s X Y₀ w c) q₀') :
    TargetUsed w q₀' ∨ EarlyRank s c (rank s.P.I (lo q₀')) := by
  obtain ⟨p,pq⟩ := hit
  rcases append_meets_iff.mp pq with old|extra
  · exact .inl ⟨_,old⟩
  obtain ⟨j,hj,d,dc,e⟩ := (roster_membership _ _ _ _ _ _ _ _ _ _).mp extra
  have dd : d < c := (show lo (rowFreeze s.P s.L s.W (ranks s.P w)
    (traces s.P X w false) (traces s.P Y₀ w true) c j) = c from lo_tab _ _) ▸ dc
  have val := (freeze_read s.P s.L s.W (ranked (ranks s.P w) j)
    (read M (traces s.P X w false) j.v) (read M (traces s.P Y₀ w true) j.v) dd).symm.trans e
  have eq := congrArg (fun z => lo (hi z)) val
  simp only [hi_cp,slot,lo_cp,rank_reads s.P w hj] at eq
  obtain ⟨hit,li⟩ := limit_match_reads s.P w hj
  exact .inr ⟨d,dd,eq ▸ rungDepth s (sh.2.2 _ _ hit) li d⟩

theorem frozenOrigin (ar : Action s R) (sh : Shape s w) (sv : Shape s v)
    (hw : Holds s R w) (book : F.Booked w v) (su : Shape s u₀) (hu : Holds s R u₀)
    (orig : F.Origin (early s X Y₀ w c) (early s D₁ Y₁ v c) u₀) :
    Frozen F w c u₀ := by
  intro p q pq
  have ap := su.2.2 _ _ pq
  have eq := su.1.2.1 _ _ pq
  have old : TargetUsed w q → Meets w p q :=
    force_pair ar sh hw ap eq (splitHold su hu pq rfl)
  rw [eq]
  rcases orig q ⟨_,pq⟩ with hit|⟨z,hz,same,link⟩
  · exact (usedEarly sh hit).imp old Or.inl
  rcases usedEarly sv hz with vz|depth
  · rcases link with ⟨lt,match'⟩|⟨atK,sx⟩|⟨atI,_⟩
    · have e : q = z := (IU4101DenseMixed.pair_split q).symm.trans
        (by rw [same,match',IU4101DenseMixed.pair_split])
      exact .inl (old ((book.below q lt).mpr (e.symm ▸ vz)))
    · have idr : rankIndex s.P F.k = lo q := by
        rw [← atK,← eq,rank_index_read ap]
      have h : Mark s v F.k (hi z) := by
        unfold Mark
        rwa [idr,same,IU4101DenseMixed.pair_split]
      have l := (book.shared (hi q) (hi z) sx).mpr h
      unfold Mark at l
      rw [idr,IU4101DenseMixed.pair_split] at l
      exact .inl (old l)
    exact .inr (.inr atI)
  exact .inr (.inl (same.symm ▸ depth))

theorem Frozen.away (fr : Frozen F w c u₀) (hit : Meets u₀ p₀' q₀') (late : LateRank F w c i) :
    Safe (rank s.P.I (lo p₀')) i := by
  rcases fr _ _ hit with old|e|eq
  · exact late.away _ _ old
  · exact late.before e
  exact eq.symm ▸ late.middle

theorem Frozen.entry (fr : Frozen F w c u₀) (hit : Meets u₀ p₀' q₀')
    (no : ¬ ∃ j, IU4102.succ j (rank s.P.I (lo p₀'))) : Meets w p₀' q₀' := by
  rcases fr _ _ hit with old|⟨_,_,a⟩|eq
  · exact old
  · exact (no a.suc).elim
  exact (no ⟨_,eq.symm ▸ F.ki⟩).elim

end IU4102Physical
