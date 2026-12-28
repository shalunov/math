import IU4102LongShape
import IU4102LateCross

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

theorem CutSide.flip (cu : CutSide F X Y₀ w c) : CutSide F.turn X Y₀ w c :=
  ⟨cu.safe,cu.sep,cu.late⟩

theorem compatibleOld (ar : Action s R) (at' : Action s T) (su : Shape s u₀) (st : Shape s u₁)
    (hu : Holds s R u₀) (ht : Holds s T u₁) : CompatibleBelow s k R T u₀ u₁ := by
  intro p q t u pq tu pk _
  have eq := su.1.2.1 _ _ pq
  have eq' := st.1.2.1 _ _ tu
  have a := splitHold su hu pq rfl
  have b := splitHold st ht tu rfl
  constructor
  · intro h
    obtain ⟨x,l,r⟩ := h.via
    exact meldPairEq (eq.symm.trans (h.eq.trans eq')) ((ar.single a l).trans (at'.single r b))
  rintro rfl
  exact ⟨eq.trans eq'.symm,pk,_,a,b⟩

theorem compatibleApart (su : Shape s u₀) (st : Shape s u₁)
    (pq : Meets u₀ p₀' q₀') (tu : Meets u₁ p₁' q₁')
    (ne : rank s.P.I (lo p₀') ≠ rank s.P.I (lo p₁')) :
    RelatedSlot s k R T p₀' p₁' ↔ q₀' = q₁' := by
  have eq := su.1.2.1 _ _ pq
  have eq' := st.1.2.1 _ _ tu
  exact iff_of_false (fun h => ne (congrArg _ h.eq))
    (fun e => ne (by rw [eq,eq',e]))

theorem compatibleContinued
    (a₀ : Move s R D₀ Y₀) (a₁ : Move s T D₁ Y₁)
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
    (su : Shape s u₀) (st : Shape s u₁) (hu : Holds s R u₀) (ht : Holds s T u₁)
    (fr : Frozen F w (S c) u₀) (fr' : Frozen F.turn v (S c) u₁)
    (run : Shape s (continued s D₀ Y w u₀ c n))
    (run' : Shape s (continued s D₁ Z v u₁ c n)) :
    CompatibleBelow s F.k R T (continued s D₀ Y w u₀ c n) (continued s D₁ Z v u₁ c n) := by
  intro p q t u pq tu pk tk
  rcases continuedEntry cu sh pq with a|⟨late,r,m,l,d,ab,li,cd,rfl,rfl⟩
  · rcases continuedEntry cv.flip sv tu with b|⟨h,_⟩
    · exact compatibleOld a₀.per a₁.per su st hu ht _ _ _ _ a b pk tk
    exact compatibleApart run run' pq tu (fr.away a (h.other tk book sh sv)).1
  rcases continuedEntry cv.flip sv tu with b|⟨_,r',m',l',d',ab',li',cd',rfl,rfl⟩
  · have swapped : LateRank F.turn.turn w (S c)
        (rank s.P.I (lo (rungSlot s D₀ r m d))) := late
    exact compatibleApart run run' pq tu
      (Ne.symm (fr'.away b (swapped.other pk (F.turnBooked book) sv sh)).1)
  rw [slot,lo_cp] at pk tk
  exact lateCross a₀ a₁ orig ty hy hz sh sv hw hv book cu cv cross inj same₀ same₁
    ab ab' li li' cd cd' pk tk

#print axioms compatibleContinued
end IU4102Physical
