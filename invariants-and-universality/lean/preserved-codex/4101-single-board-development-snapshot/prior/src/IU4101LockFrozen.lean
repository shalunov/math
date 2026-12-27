import IU4101LockIncidence
open IU4101LookupBank IU4101UniformRawLeaf IU4101RenderedObservation IU4101MovedCoordinate
open IU4101SafeRungCutoff IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101LimitMarkerDigits
open IU4101BottomBoard
open IU4101DistinctRows IU4101ProjectedRoster IU4101ContinuationRoster IU4101LateSlotsFresh
open IU4101RungSpacing IU4101DistinctOldMatches IU4101CanonicalRawPoint IU4101LookupPoolAlignment
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101ConeSupport IU4101LimitLocation IU4101FrozenAncestors IU4101PhysicalFreeze IU4101TypedGuardTests
open IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords IU4101DepthSort
open IU4101DemandCoordinates IU4101SortedDemandClosure IU4101ContinuationDenseLean
open IU4101SignedDemandRoster IU4101CoreRequestSequence IU4101SingleMatching
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101MatchingCertificate
open IU4101FreezeRoster IU4101ClosedPathFreeze IU4101FiniteTreeExtension IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
noncomputable section
namespace IU4101Lock
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 50000000
set_option maxRecDepth 17500

variable {P : RawPlan M} {L W U x y : M.obj} {w p q : N M}

variable (s : Setting M) {v Z : M.obj} {c : N M}

abbrev early (x v : M.obj) (w c : N M) :=
  append w (freezeRoster s.P s.L s.W (ranks s.P w) (traces s.P x w false)
    (traces s.P v w true) c (lo (chosen s.P w)))

abbrev long (x v y Z : M.obj) (w c : N M) :=
  IU4101ContinuationRoster.run s.P s.L s.W (rankRows s.P w)
    (Out s.P x w false) (Out s.P y w true) Z (early s x v w c) c (len s.P w)

def IsRung (p : N M) :=
  TripleRank M.omega s.P.a s.z (rank s.P.I (lo p)) ∧
  ∃ j, IU4102.succ j (rank s.P.I (lo p))

def Clear (w c : N M) :=
  ∀ a j d : N M, a < lo (touchedRanks w) → j < lo (chosen s.P w) → c ≤ d →
    Safe (rank s.P.I (look (touchedRanks w) a))
      (rank s.P.I (rungIndex s.P s.L (ranked (ranks s.P w) j) d))

theorem rung (old : ClosedShape s.P s.L s.W w)
    {j : N M} (hj : j < lo (chosen s.P w)) (d : N M) (path : M.obj) :
    IsRung s (slot s.P s.L s.W (ranked (ranks s.P w) j) path d) := by
  obtain ⟨_,_,_,_,_,_,_,diagram⟩ := s.diagram
  obtain ⟨mt,li⟩ := limit_match_reads s.P w hj
  let r := lo (lo (pairAt s.P w j))
  have ar : active s.P r := old.2.2 _ _ mt
  obtain ⟨i,ir⟩ := (s.trees.spaced.omegaSlots _ (active_mem ar) li d.v).mpr d.ok
  have rankEq := (rung_actual s.trees.height s.trees.ladders diagram ar li d).2.2
  have eq := rankEq.trans (rung_read s.trees.ladders ir)
  simp only [IsRung,slot,lo_cp,rank_reads s.P w hj]
  exact ⟨eq.symm ▸ s.allocation _ _ _ ir,_,(rung_predecessor s.trees s.zero s.allocation ar li d).2⟩

theorem early_origin (old : ClosedShape s.P s.L s.W w)
    (m : Meets (early s x v w c) p q) : Meets w p q ∨ IsRung s p := by
  rcases append_meets_iff.mp m with a|a
  · exact .inl a
  obtain ⟨j,hj,d,dc,e⟩ := (roster_membership _ _ _ _ _ _ _ _ _ _).mp a
  have dd : d < c := (show lo (rowFreeze s.P s.L s.W (ranks s.P w)
    (traces s.P x w false) (traces s.P v w true) c j) = c from lo_tab _ _) ▸ dc
  have val := (freeze_read s.P s.L s.W (ranked (ranks s.P w) j)
    (read M (traces s.P x w false) j.v) (read M (traces s.P v w true) j.v) dd).symm.trans e
  have eq := congrArg lo val
  simp only [lo_cp] at eq
  exact .inr (eq ▸ rung s old hj d _)

theorem late_origin (old : ClosedShape s.P s.L s.W w) (safe : Clear s w c)
    (m : Meets (long s x v y Z w c) p q) :
    Meets (early s x v w c) p q ∨
    (IsRung s p ∧ ∀ i j, Meets w i j → Safe (rank s.P.I (lo i)) (rank s.P.I (lo p))) := by
  rcases (run_membership _ _ _ _ _ _ _ _ _ _ _ _).mp m with a|a
  · exact .inl a
  obtain ⟨j,k,hj,_,e,_⟩ := a
  obtain ⟨i,hi,_,a,_⟩ := projection s.P w hj
  rw [← a] at e
  apply Or.inr
  rw [← e]
  refine ⟨rung s old hi _ _,?_⟩
  rintro u t ⟨l,lh,eq⟩
  have h := safe l i (plus c k) (by rwa [touchedRanks,lo_tab]) hi (leP _ _)
  simpa only [touched_read w lh,eq,slot,lo_cp] using h

theorem old_or_rung (old : ClosedShape s.P s.L s.W w) (safe : Clear s w c)
    (m : Meets (long s x v y Z w c) p q) : Meets w p q ∨ IsRung s p := by
  rcases late_origin s old safe m with t|a
  · exact early_origin s old t
  · exact .inr a.1

/-- The precise no-new-incidence assertion after the split. Newly
matched nodes are on spaced rungs and avoid every old neighboring
rank. All endpoints of an edge were already in the finite freeze. -/
theorem edges_early (old : ClosedShape s.P s.L s.W w) (safe : Clear s w c)
    {i j k l : N M} (ij : Meets (long s x v y Z w c) i j)
    (kl : Meets (long s x v y Z w c) k l)
    (pr : IU4102.succ (rank s.P.I (lo i)) (rank s.P.I (lo k))) :
    Meets (early s x v w c) i j ∧ Meets (early s x v w c) k l := by
  constructor
  · rcases late_origin s old safe ij with t|f
    · exact t
    rcases old_or_rung s old safe kl with u|g
    · exact ((f.2 k l u).2.2 pr).elim
    · exact (triple_ranks_not_adjacent s.P.H s.zero f.1.1 g.1 pr).elim
  · rcases late_origin s old safe kl with t|f
    · exact t
    rcases old_or_rung s old safe ij with u|g
    · exact ((f.2 i j u).2.1 pr).elim
    · exact (triple_ranks_not_adjacent s.P.H s.zero g.1 f.1.1 pr).elim

theorem preserve_incidence (old : ClosedShape s.P s.L s.W w) (safe : Clear s w c)
    (locks : Incidence s.P x y (early s x v w c)) :
    Incidence s.P x y (long s x v y Z w c) := by
  intro i j k l ij kl pr
  obtain ⟨a,b⟩ := edges_early s old safe ij kl pr
  exact locks i j k l a b pr

end IU4101Lock
