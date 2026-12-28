import IU4102LongRun
import IU4102FrozenLocks
import IU4102MeldShape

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

theorem continuedShape (n : N M) (ar : Action s R) (cu : CutSide F X Y₀ w c)
    (sh : Shape s w) (su : Shape s u₀) (hu : Holds s R u₀)
    (fr : Frozen F w (S c) u₀) (pre : Pre (early s X Y₀ w (S c)) u₀)
    (rows : StartRoster s X Y₀ Y w c) :
    Shape s (continued s X Y w u₀ c n) := by
  have new : Roster s.P s.L s.W (rankRows s.P w) (Out s.P X w false)
      (Out s.P Y w true) u₀ (S c) (len s.P w) := by
    refine ⟨rows.ready,fun i d hi hd => meets_mono pre (rows.earlier i d hi hd),?_,rows.disjoint⟩
    intro i d hi hd
    have late := cu.lateRank sh hi hd
    constructor
    · rintro ⟨q,mq⟩
      have bad := (fr.away mq late).1
      exact bad (by rw [slot,lo_cp])
    rintro ⟨p,pm⟩
    have bad := (fr.away pm late).1
    exact bad (by rw [su.1.2.1 _ _ pm,slot,lo_cp])
  exact (actual_continuation_roster (Z:=constantLength n) s.trees ar su hu new).1

theorem continuedPaths (pre : Pre (early s X Y₀ w (S c)) u₀)
    (rows : StartRoster s X Y₀ Y w c) (hit : Meets w (cp r m) (cp r l))
    (li : IU4102.lim (rank s.P.I r)) (dn : d < n) :
    Meets (continued s X Y w u₀ c n) (slot s.P s.L s.W r (rawPath (rank s.P.I r) X m) d)
      (slot s.P s.L s.W r (rawPath (rank s.P.I r) Y l) d) := by
  apply (run_membership _ _ _ _ _ _ _ _ _ _ _ _).mpr
  exact ((run_membership _ _ _ _ _ _ _ _ _ _ _ _).mp (keep_paths s n rows hit li dn)).imp_left
    (meets_mono pre)

theorem oldRelated (ar : Action s R) (at' : Action s T) (su : Shape s u₀) (st : Shape s u₁)
    (hu : Holds s R u₀) (ht : Holds s T u₁) (book : F.Booked u₀ u₁)
    (pq : Meets u₁ p₁' q₀') (rel : RelatedSlot s F.k R T p₀' p₁') : Meets u₀ p₀' q₀' := by
  have eq := rel.eq.trans (st.1.2.1 _ _ pq)
  have ap := st.2.2 _ _ pq
  obtain ⟨x,mx,nx⟩ := rel.via
  cases at'.single nx (splitHold st ht pq rfl)
  exact force_pair ar su hu (rel.eq.symm ▸ ap) eq mx
    ((book.below _ (eq ▸ rel.below)).mpr ⟨_,pq⟩)

theorem meldEntry (ar : Action s R) (at' : Action s T)
    (cu : CutSide F X Y₀ w c) (cv : CutSide F.turn D₁ Y₁ v c)
    (sh : Shape s w) (sv : Shape s v) (orig : F.Booked w v)
    (su : Shape s u₀) (st : Shape s u₁) (hu : Holds s R u₀) (ht : Holds s T u₁)
    (book : F.Booked u₀ u₁) (merged : Meld s F.k R T (continued s X Y w u₀ c n)
      (continued s D₁ Z v u₁ c n) t) (hit : Meets t p₀' q₀') :
    Meets u₀ p₀' q₀' ∨ LateRank F w (S c) (rank s.P.I (lo p₀')) := by
  rcases (merged.spec _ _).mp hit with h|⟨q',h,rel⟩
  · exact (continuedEntry cu sh h).imp_right And.left
  rcases continuedEntry cv sv h with old|⟨late,_⟩
  · exact .inl (oldRelated ar at' su st hu ht book old rel)
  rw [rel.eq]
  exact .inr (late.other rel.rev.below orig sh sv)

end IU4102Physical
