import IU4101LockPlace
open IU4101LookupBank IU4101UniformRawLeaf IU4101RenderedObservation IU4101MovedCoordinate
open IU4101SafeRungCutoff IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101LimitMarkerDigits
open IU4101BottomBoard
open IU4101DistinctRows IU4101ProjectedRoster IU4101ContinuationRoster IU4101LateSlotsFresh
open IU4101RungSpacing IU4101DistinctOldMatches IU4101CanonicalRawPoint IU4101LookupPoolAlignment
open IU4101RawCoordinates IU4101SelectedTail IU4101FreeSlotAction IU4101PhysicalChildFiber
open IU4101FreeFreshMatch IU4101PhysicalConeAction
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


variable (s : Setting M) {n r l : N M}

theorem prefill (hy : M.mem y s.P.X) (st : Stage s.P s.L s.W x y n w)
    (no : ¬ Gap s.P s.L s.W x y n) (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    (l : N M) :
    ∃ v, Pre w v ∧ Stage s.P s.L s.W x y n v ∧ Rungs s.P s.L s.W y n v r l := by
  let path := rawPath (rank s.P.I r) y l
  let f := slot s.P s.L s.W r path
  have df : MapCode f := fun dj => slot_code s.P s.L s.W (Num.const r) (V.const path) dj
  have advance (d u : N M) (_dn : d < n) (_p : Pre w u) (cl : Stage s.P s.L s.W x y n u)
      (seen : Visited f u d) (fresh : ¬ TargetUsed u (f d)) :
      ∃ v, Pre u v ∧ Stage s.P s.L s.W x y n v ∧ TargetUsed v (f d) := by
    have act := active_slot s.trees ar li path d
    have pred := (rung_predecessor s.trees s.zero s.allocation ar li d).2
    have par : IU4101AddressedFreshMatch.Covered s.P s.L s.W u (lo (f d)) (hi (f d)) := by
      intro z za a h b ah rH ds
      obtain ⟨ad,eq⟩ := target_ancestor_slot s.trees ar li (raw_limit_maps hy ar li l) d za ah rH ds
      rcases ad with rfl|ad
      · exact .inl (eq.symm.trans (IU4101DenseMixed.pair_split (f a)).symm)
      · exact .inr (eq ▸ seen a ad)
    have rs : Rungs s.P s.L s.W y n u (lo (f d)) (hi (f d)) := by
      intro lim
      simp only [f,slot,lo_cp] at lim
      exact (lim.2 ⟨_,pred⟩).elim
    rw [← IU4101DenseMixed.pair_split (f d)] at fresh ⊢
    exact insert_slot s.trees no cl act fresh par rs
  obtain ⟨v,p,cl,seen⟩ := sweep (b:=n) st df advance
  exact ⟨v,p,cl,fun _ => seen⟩

theorem one (hy : M.mem y s.P.X) (st : Stage s.P s.L s.W x y n w)
    (no : ¬ Gap s.P s.L s.W x y n) (ar : active s.P r)
    (fresh : ¬ TargetUsed w (cp r l))
    (earlier : IU4101AddressedFreshMatch.Covered s.P s.L s.W w r l) :
    ∃ v, Pre w v ∧ Stage s.P s.L s.W x y n v ∧ TargetUsed v (cp r l) := by
  by_cases li : IU4102.lim (rank s.P.I r)
  · obtain ⟨u,p,stage,rs⟩ := prefill s hy st no ar li l
    by_cases seen : TargetUsed u (cp r l)
    · exact ⟨u,p,stage,seen⟩
    have par : IU4101AddressedFreshMatch.Covered s.P s.L s.W u r l :=
      fun t a d h b ah ir dc => (earlier t a d h b ah ir dc).imp_right (use_mono p)
    obtain ⟨v,b,sv,used⟩ := insert_slot s.trees no stage ar seen par rs
    exact ⟨v,structural_prefix_trans p b,sv,used⟩
  · exact insert_slot s.trees no st ar fresh earlier (fun h => (li h).elim)

/-- Complete the actual ancestor-ordered roster. Each new limit is
preceded by a second internal finite induction on the physical prefix
of its very target. This works even when that limit precedes a rung
in the original row schedule. -/
theorem complete_roster (hy : M.mem y s.P.X) (st : Stage s.P s.L s.W x y n w)
    (no : ¬ Gap s.P s.L s.W x y n) (c : N M) :
    let v := scheduled s.P s.L s.W y c
    ∃ t, Pre w t ∧ Stage s.P s.L s.W x y n t ∧ Visited (look v) t (lo v) := by
  intro v
  have df : MapCode (look v) := fun d => (Num.const v).look d
  obtain ⟨_,activeList,order⟩ := actual_guard_schedule (y:=y) s.trees s.trees.height c
  apply sweep st df
  intro i u il _ stage seen fresh
  have par : IU4101AddressedFreshMatch.Covered s.P s.L s.W u (lo (look v i)) (hi (look v i)) := by
    intro z za d h b ah rH ds
    rcases order i il z za d h b ah rH ds with eq|⟨j,ji,eq⟩
    · exact .inl (eq.symm.trans (IU4101DenseMixed.pair_split (look v i)).symm)
    · exact .inr (eq ▸ seen j ji)
  rw [← IU4101DenseMixed.pair_split (look v i)] at fresh ⊢
  exact one s hy stage no (activeList i il) fresh par

end IU4101Lock
