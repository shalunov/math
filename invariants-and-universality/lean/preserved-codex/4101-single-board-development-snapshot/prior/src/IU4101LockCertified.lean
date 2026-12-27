import IU4101LockSchedule
open IU4101LookupBank IU4101UniformRawLeaf IU4101RenderedObservation IU4101MovedCoordinate
open IU4101SafeRungCutoff IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101LimitMarkerDigits
open IU4101BottomBoard
open IU4101DistinctRows IU4101ProjectedRoster IU4101ContinuationRoster IU4101LateSlotsFresh
open IU4101RungSpacing IU4101DistinctOldMatches IU4101CanonicalRawPoint IU4101LookupPoolAlignment
open IU4101RawCoordinates IU4101SelectedTail IU4101FreeSlotAction IU4101PhysicalChildFiber
open IU4101FreeFreshMatch IU4101PhysicalConeAction
open IU4101LimitCoordinateMatch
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


variable {n : N M}

theorem locked_test (trees : AddressTrees M.omega P.a L W)
    (st : Stage P L W x y n w) (hx : M.mem x P.X) (hy : M.mem y P.X)
    {r l d : N M} {m : M.obj} {b : Bool} (ar : active P r)
    (t : TargetUsed w (cp r l))
    (u : TargetUsed w (secondary P L W y (cp r (cp l (cp d (asN M m))))))
    (dn : d < n) (bit : RawTest y (rank P.I r) l.v d.v m ↔ b = true) :
    CoordinateProof P L W x w (rank P.I r) l.v d.v m b := by
  obtain ⟨k,hit,pin⟩ := pinned_at st.1 ar t
  by_cases z : IU4102.void (rank P.I r)
  · exact .bottom z pin ((st.2.base r k l hit z d dn m).trans bit)
  by_cases s : ∃ i, IU4102.succ i (rank P.I r)
  · simp only [secondary,lo_cp,hi_cp,ite_eq_left s] at u
    obtain ⟨i,h⟩ := s
    obtain ⟨e,ai⟩ := before_rank_actual ar trees.height h
    obtain ⟨k',lower,pn⟩ := pinned_at st.1 ai u
    have eq := incidence_atom st.2.edges lower hit (by simpa only [lo_cp,e] using h) m
    simp only [lo_cp,hi_cp] at eq
    rw [e] at pn
    exact .edge h pin pn (eq.trans bit)
  have li : IU4102.lim (rank P.I r) := ⟨z,s⟩
  exact limit_proof_from_slots trees hx hy ar li hit (st.2.path r k l hit li d dn) bit

theorem locked_atom (trees : AddressTrees M.omega P.a L W)
    (st : Stage P L W x y n w) (hx : M.mem x P.X) (hy : M.mem y P.X)
    {j : N M} {b : Bool} (used : Inspected P L W y w j)
    (dn : lo (hi (hi (numeric P j))) < n) (hit : IU4102.row P.O j.v y ↔ b = true) :
    PinnedTest P L W x w j b := by
  by_cases found : ∃ i k d m, readCoord P j.v i k d m
  · obtain ⟨i,k,d,m,c⟩ := found
    by_cases valid : usable P i k d m
    · obtain ⟨a,g⟩ := used ⟨_,i,k,d,m,c,valid,rfl⟩
      rw [numeric_exact c valid] at a g dn
      let l : N M := ⟨k,valid.2.1⟩
      let o : N M := ⟨d,valid.2.2.1⟩
      have f : RawTest y i l.v o.v m ↔ b = true :=
        ((oldRow_test P c y).trans (and_iff_right hy)).symm.trans hit
      have acti := rank_index_actual (P:=P) valid.1
      have lk : asN M k = l := asN_v l
      have onum : asN M d = o := asN_v o
      simp only [packed,primary,lo_cp,hi_cp,lk,onum] at a g dn
      refine .inl (.inr ⟨i,k,d,m,c,?_⟩)
      have pr := locked_test (m:=m) (b:=b) trees st hx hy acti.2 a g dn
      rw [acti.1] at pr
      exact pr f
    · have no := unusable_false hy c valid
      have f : b = false := by
        cases b
        · rfl
        · exact (no (hit.mpr rfl)).elim
      exact .inr ⟨f,i,k,d,m,c,valid⟩
  · exact .inl (.inl ⟨hit.mp ((oldRow_blank P j found y).mpr hy),found⟩)

theorem certified (trees : AddressTrees M.omega P.a L W) {C R : M.obj}
    (basis : Refined P C R) {c : N M} (inRow : IU4102.row R c.v y)
    (st : Stage P L W x y (window P c) w) (hx : M.mem x P.X)
    (seen : Visited (look (scheduled P L W y c)) w (lo (scheduled P L W y c))) :
    Checked P L W x w c := by
  have hy := ((basis.rows c y).mp inRow).1
  intro j jc nz
  have use (a : N M) (h : Member (demandRow P L W y c j) a) : TargetUsed w a := by
    obtain ⟨i,ih,rfl⟩ := (actual_guard_schedule (y:=y) trees trees.height c).1 j a jc h
    exact seen _ ih
  have obs : Inspected P L W y w (readAtom c j) := fun can =>
    ⟨use _ ((demand_row_members _ _ _ _ _ _ _).mpr ⟨nz,can,.inl rfl⟩),
     use _ ((demand_row_members _ _ _ _ _ _ _).mpr ⟨nz,can,.inr rfl⟩)⟩
  have sign := ((basis.signed_rows _ _).mp (((basis.rows c y).mp inRow).2 j jc nz)).2
  unfold signed at sign
  constructor
  · intro z
    rw [ite_eq_left z] at sign
    exact locked_atom trees st hx hy obs (in_window P c jc) ⟨fun _ => rfl,fun _ => sign⟩
  · intro non
    rw [ite_eq_right non] at sign
    exact locked_atom trees st hx hy obs (in_window P c jc)
      ⟨fun r => (sign r).elim,fun f => Bool.noConfusion f⟩

end IU4101Lock
