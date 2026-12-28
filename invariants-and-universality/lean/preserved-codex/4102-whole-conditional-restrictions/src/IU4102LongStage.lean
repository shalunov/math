import IU4102LongCompatible
import IU4102NearStart
import IU4102ContinuingOuter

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

theorem meldStage (a₀ : Move s R X Y₀) (at' : Action s T) (hy : M.mem Y s.P.X)
    (cu : CutSide F X Y₀ w c) (cv : CutSide F.turn D₁ Y₁ v c)
    (sh : Shape s w) (sv : Shape s v) (hw : Holds s R w) (orig : F.Booked w v)
    (su : Shape s u₀) (st : Shape s u₁) (hu : Holds s R u₀) (ht : Holds s T u₁)
    (book : F.Booked u₀ u₁) (fr : Frozen F w (S c) u₀)
    (inc : Incidence s.P X Y u₀)
    (bottom : ∀ l : N M, TargetUsed w (cp (rankIndex s.P s.z) l) →
      read M (read M Y s.z) l.v = read M (read M Y₀ s.z) l.v)
    (pre : Pre (early s X Y₀ w (S c)) u₀) (rows : StartRoster s X Y₀ Y w c)
    (merged : Meld s F.k R T (continued s X Y w u₀ c n)
      (continued s D₁ Z v u₁ c n) t) (sht : Shape s t) :
    Stage s.P s.L s.W X Y n t ∧ Pre u₀ t ∧ F.Outer u₀ t := by
  have sub := structural_prefix_trans (run_extends_word _ _ _ _ _ _ _ _ _ _) merged.pre
  have new : ∀ p q, Meets t p q → Meets u₀ p q ∨ LateRank F w (S c) (rank s.P.I (lo p)) :=
    fun p q h => meldEntry a₀.per at' cu cv sh sv orig su st hu ht book merged h
  exact ⟨⟨sht,frozenLocks F a₀ hy sh hw fr (.ofPre sub) new inc bottom
    (fun _ _ _ hit li _ dn => meets_mono merged.pre (continuedPaths pre rows hit li dn))⟩,
    sub,fun _ _ hit => (new _ _ hit).imp_right LateRank.outside⟩

theorem closedAt (move : Move s R X Y₀) (sh : Shape s w) (hw : Holds s R w) (c : N M) :
    Pre w (early s X Y₀ w c) ∧ Shape s (early s X Y₀ w c) ∧ Holds s R (early s X Y₀ w c) :=
  actual_closed_freeze_extension s.trees move.per sh hw
    (actual_old_paths move.per sh hw ((s.P.raw _).mpr move.source)
      ((s.P.raw _).mpr move.target) move.acts) c

end IU4102Physical
