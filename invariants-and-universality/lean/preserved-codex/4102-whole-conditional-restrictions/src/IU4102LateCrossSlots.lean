import IU4102LateCrossPaths
import IU4102MeldSlots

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
variable {s : Setting M} {R T A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable {θ F₀ t' u' v' h' S' J D p f B : M.obj}
variable {n₀ n₁ w₀ w₁ : N M}
variable {l' m' b₀ b₁ : N M}

open IU4101WholeRosterCutoff IU4101SafeRungCutoff IU4101ExtractOldPaths
open IU4101FreezeRoster IU4101ContinuationSeparation IU4101LimitMarkerDigits IU4101PathCutoff
open IU4101LimitSlotBorel IU4101FreeSlotAction IU4101PathPrefixTransport IU4101CanonicalPaths
open IU4101RecordKeyFilter
variable {F : Layout s} {c r' a b d' : N M}

theorem rungSlotsEq (ar : active s.P r) (ar' : active s.P r')
    (li : IU4102.lim (rank s.P.I r)) (li' : IU4102.lim (rank s.P.I r'))
    (eq : rungSlot s Y r a d = rungSlot s Z r' b d') : r = r' ∧ d = d' := by
  have rr : rungIndex s.P s.L r d = rungIndex s.P s.L r' d' := by
    simpa only [rungSlot,slot,lo_cp] using congrArg lo eq
  have one := (rung_info s ar li d).2
  rw [rr] at one
  obtain ⟨rk,dd⟩ := s.trees.spaced.noOverlap _ _ _ _ _ (active_mem ar)
    (active_mem ar') one (rung_info s ar' li' d').2
  exact ⟨(rank_index_read ar).symm.trans (by rw [rk,rank_index_read ar']),N.ext dd⟩

theorem rungSlotsPrefix (hy : M.mem Y s.P.X) (hz : M.mem Z s.P.X)
    (ar : active s.P r) (li : IU4102.lim (rank s.P.I r)) (cd : c ≤ d)
    (eq : rungSlot s Y r a d = rungSlot s Z r b d) : rungSlot s Y r a c = rungSlot s Z r b c := by
  have lookup := slot_iff_prefix_digits s.trees ar li (raw_limit_maps hy ar li a)
    (raw_limit_maps hz ar li b)
  exact (lookup c).mpr fun j jc => (lookup d).mp eq j (ll jc cd)

theorem relatedRungSlots (a₀ : Move s R D₀ Y₀) (a₁ : Move s T D₁ Y₁)
    (sh : Shape s w) (sv : Shape s v) (hw : Holds s R w) (hv : Holds s T v)
    (left : Meets w (cp r m) (cp r a)) (right : Meets v (cp r' m') (cp r' b))
    (li : IU4102.lim (rank s.P.I r)) (li' : IU4102.lim (rank s.P.I r'))
    (lt : M.mem (rank s.P.I (rungIndex s.P s.L r d)) k) :
    RelatedSlot s k R T (rungSlot s D₀ r m d) (rungSlot s D₁ r' m' d') ↔
      rungSlot s Y₀ r a d = rungSlot s Y₁ r' b d' := by
  have ar : active s.P r := by simpa only [lo_cp] using sh.2.2 _ _ left
  have ar' : active s.P r' := by simpa only [lo_cp] using sv.2.2 _ _ right
  have mr := slot_moves s.trees a₀.per ar li (raw_limit_maps ((s.P.raw _).mpr a₀.source) ar li m)
    (movedTrace a₀ sh hw left li) d
  have mt := slot_moves s.trees a₁.per ar' li' (raw_limit_maps ((s.P.raw _).mpr a₁.source) ar' li' m')
    (movedTrace a₁ sv hv right li') d'
  constructor
  · intro rel
    obtain ⟨x,rx,tx⟩ := rel.via
    refine meldPairEq ?_ ((a₀.per.single mr rx).trans (a₁.per.single mt tx).symm)
    simpa only [rungSlot,slot,lo_cp] using rel.eq
  intro eq
  refine ⟨?_,?_,_,mr,?_⟩
  · simpa only [rungSlot,slot,lo_cp] using congrArg lo eq
  · simpa only [rungSlot,slot,lo_cp] using lt
  unfold rungSlot at eq
  rw [eq]
  exact mt

#print axioms rungSlotsEq
#print axioms rungSlotsPrefix
#print axioms relatedRungSlots

end IU4102Physical
