import IU4102Meld
import IU4102JointCut
import IU4102LateCrossSlots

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


theorem CutSide.lateOrigin (cu : CutSide F D₀ Y₀ w c) (ar : active s.P r)
    (hit : TargetUsed w (cp r a)) (li : IU4102.lim (rank s.P.I r))
    (late : S c ≤ d) (lt : M.mem (rank s.P.I (rungIndex s.P s.L r d)) F.k) :
    M.mem (rank s.P.I r) F.k ∨ rank s.P.I r = F.k := by
  have o := IU4103.ordMember s.trees.height F.ka
  rcases IU4103.compareOrd s.P.H (IU4103.ordMember s.trees.height (active_mem ar)) o with yes|no
  · exact yes
  have ji := cu.late r a d hit li no (le_of_lt (Sle.mp late))
  exact (IU4101.irref s.P.H _ (o.1 _ (o.1 _ (o.1 _ lt _ ji) _ (IU4103.succMem F.ij))
    _ (IU4103.succMem F.ki))).elim

/-- A common old slot at the cutoff forces equality of the entire paths,
both before and after perturbing the two diagrams. -/
theorem crossPaths (a₀ : Move s R D₀ Y₀) (a₁ : Move s T D₁ Y₁)
    (orig : F.Typed Y₀ Y₁) (ty : F.Typed Y Z) (hy : M.mem Y s.P.X) (hz : M.mem Z s.P.X)
    (sh : Shape s w) (hw : Holds s R w) (book : F.Booked w v)
    (cu : CutSide F D₀ Y₀ w c)
    (cross : ∀ m n d : N M, IU4102.lim F.k → Mark s w F.k m → Mark s v F.k n →
      c ≤ d → slot s.P s.L s.W (rankIndex s.P F.k) (rawPath F.k Y₀ m) d =
        slot s.P s.L s.W (rankIndex s.P F.k) (rawPath F.k Y₁ n) d →
      SharedIndex F.c₀ F.c₁ m.v n.v)
    (inj : LimitInjective s D₀)
    (left : Meets w (cp r m) (cp r a)) (right : TargetUsed v (cp r b))
    (li : IU4102.lim (rank s.P.I r))
    (low : M.mem (rank s.P.I r) F.k ∨ rank s.P.I r = F.k)
    (eq : rungSlot s Y₀ r a c = rungSlot s Y₁ r b c) :
    rawPath (rank s.P.I r) Y₀ a = rawPath (rank s.P.I r) Y₁ b ∧
      rawPath (rank s.P.I r) Y a = rawPath (rank s.P.I r) Z b := by
  have ar : active s.P r := by simpa only [lo_cp] using sh.2.2 _ _ left
  have tgt₀ := (s.P.raw _).mpr a₀.target
  have tgt₁ := (s.P.raw _).mpr a₁.target
  rcases low with rk|rk
  · have old := sharedPath tgt₀ tgt₁ ar (belowCell orig.1 rk b.v)
    obtain ⟨p,pb⟩ := (book.below (cp r b) (by rwa [lo_cp])).mpr right
    have pe : p = cp r (hi p) := (IU4101DenseMixed.pair_split p).symm.trans (by
      rw [show lo p = r from (sh.1.2.1 _ _ pb).trans (lo_cp _ _)])
    have mt : Meets w (cp r (hi p)) (cp r b) := pe ▸ pb
    have ab := cu.targetSeparates inj a₀ sh hw left mt li (by
      unfold rungSlot
      rw [old]
      exact eq)
    subst a
    exact ⟨old,sharedPath hy hz ar (belowCell ty.1 rk b.v)⟩
  have shared : SharedIndex F.c₀ F.c₁ a.v b.v := by
    apply cross a b c (rk ▸ li) _ _ (IU823FO.refl _)
    · rw [← rk,rank_index_read ar]
      exact eq
    · rw [Mark,← rk,rank_index_read ar]
      exact ⟨_,left⟩
    · rwa [Mark,← rk,rank_index_read ar]
  exact ⟨sharedPath tgt₀ tgt₁ ar (by rw [rk]; exact orig.2.1 _ _ shared),
    sharedPath hy hz ar (by rw [rk]; exact ty.2.1 _ _ shared)⟩

/-- Late lower rung matches across the two lists are compatible.
Only the left source needs a repetition-free limit roster. -/
theorem lateCross (a₀ : Move s R D₀ Y₀) (a₁ : Move s T D₁ Y₁)
    (orig : F.Typed Y₀ Y₁) (ty : F.Typed Y Z) (hy : M.mem Y s.P.X) (hz : M.mem Z s.P.X)
    (sh : Shape s w) (sv : Shape s v) (hw : Holds s R w) (hv : Holds s T v)
    (book : F.Booked w v) (cu : CutSide F D₀ Y₀ w c) (cv : CutSide F D₁ Y₁ v c)
    (cross : ∀ m n d : N M, IU4102.lim F.k → Mark s w F.k m → Mark s v F.k n →
      c ≤ d → slot s.P s.L s.W (rankIndex s.P F.k) (rawPath F.k Y₀ m) d =
        slot s.P s.L s.W (rankIndex s.P F.k) (rawPath F.k Y₁ n) d →
      SharedIndex F.c₀ F.c₁ m.v n.v)
    (inj : LimitInjective s D₀)
    (same₀ : ∀ r l d, TargetUsed w (cp r l) → IU4102.lim (rank s.P.I r) → d < S c →
      rungSlot s Y₀ r l d = rungSlot s Y r l d)
    (same₁ : ∀ r l d, TargetUsed v (cp r l) → IU4102.lim (rank s.P.I r) → d < S c →
      rungSlot s Y₁ r l d = rungSlot s Z r l d)
    (left : Meets w (cp r m) (cp r a)) (right : Meets v (cp r' m') (cp r' b))
    (lim : IU4102.lim (rank s.P.I r)) (lim' : IU4102.lim (rank s.P.I r'))
    (late : S c ≤ d) (late' : S c ≤ d')
    (lt : M.mem (rank s.P.I (rungIndex s.P s.L r d)) F.k)
    (lt' : M.mem (rank s.P.I (rungIndex s.P s.L r' d')) F.k) :
    RelatedSlot s F.k R T (rungSlot s D₀ r m d) (rungSlot s D₁ r' m' d') ↔
      rungSlot s Y r a d = rungSlot s Z r' b d' := by
  have ar : active s.P r := by simpa only [lo_cp] using sh.2.2 _ _ left
  have ar' : active s.P r' := by simpa only [lo_cp] using sv.2.2 _ _ right
  have low := cv.lateOrigin ar' ⟨_,right⟩ lim' late' lt'
  rw [relatedRungSlots a₀ a₁ sh sv hw hv left right lim lim' lt]
  by_cases eq : r = r' ∧ d = d'
  · obtain ⟨rfl,rfl⟩ := eq
    have force := crossPaths a₀ a₁ orig ty hy hz sh hw book cu cross inj left ⟨_,right⟩ lim low
    have cd := le_of_lt (Sle.mp late)
    constructor
    · intro old
      have hc := rungSlotsPrefix ((s.P.raw _).mpr a₀.target) ((s.P.raw _).mpr a₁.target) ar lim cd old
      unfold rungSlot
      rw [(force hc).2]
    intro new
    have hc := rungSlotsPrefix hy hz ar lim cd new
    rw [← same₀ r a c ⟨_,left⟩ lim (next c),← same₁ r b c ⟨_,right⟩ lim (next c)] at hc
    unfold rungSlot
    rw [(force hc).1]
  exact ⟨fun e => (eq (rungSlotsEq ar ar' lim lim' e)).elim,
    fun e => (eq (rungSlotsEq ar ar' lim lim' e)).elim⟩

#print axioms CutSide.lateOrigin
#print axioms crossPaths
#print axioms lateCross

end IU4102Physical
