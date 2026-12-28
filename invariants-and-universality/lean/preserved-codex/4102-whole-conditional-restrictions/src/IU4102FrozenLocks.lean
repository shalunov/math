import IU4102FrozenOrigin
import IU4102ContinuingState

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
variable {s : Setting M} {R T a A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable {θ F₀ t' u' v' h' S' J D p f B : M.obj}
variable {n₀ n₁ w₀ w₁ : N M}

open IU4101RecordKeyFilter IU4101DualSuccessorPlacement
variable {H : M.obj} {low up downBits upBits : N M}

open IU4101RungSpacing IU4101MovedCoordinate
variable {F : Layout s} {c u b : N M}

/-- A late extension creates no new adjacent pair, even if it contains
slots from both original rosters. -/
theorem Frozen.incidence (fr : Frozen F w c u) (old : WordSubset u b)
    (new : ∀ p q, Meets b p q → Meets u p q ∨ LateRank F w c (rank s.P.I (lo p))) :
    Incidence s.P X Y b ↔ Incidence s.P X Y u := by
  constructor
  · exact fun edge i j k l ij kl pr => edge i j k l (old _ _ ij) (old _ _ kl) pr
  intro edge i j k l ij kl pr
  rcases new _ _ ij with ij'|a
  · rcases new _ _ kl with kl'|d
    · exact edge _ _ _ _ ij' kl' pr
    exact ((fr.away ij' d).2.1 pr).elim
  rcases new _ _ kl with kl'|d
  · exact ((fr.away kl' a).2.2 pr).elim
  exact (triple_ranks_not_adjacent s.P.H s.zero a.triple d.triple pr).elim

theorem Frozen.originalEntry (fr : Frozen F w c u)
    (new : ∀ p q, Meets b p q → Meets u p q ∨ LateRank F w c (rank s.P.I (lo p)))
    (hit : Meets b (cp r m) (cp r l)) (no : ¬ ∃ i, IU4102.succ i (rank s.P.I r)) :
    Meets w (cp r m) (cp r l) := by
  have avoid : ¬ ∃ i, IU4102.succ i (rank s.P.I (lo (cp r m))) := by rwa [lo_cp]
  rcases new _ _ hit with early|late
  · exact fr.entry early avoid
  exact (avoid late.suc).elim

theorem frozenLocks (F : Layout s) (move : Move s R X Y₀) (hy : M.mem Y s.P.X)
    (sh : Shape s w) (hw : Holds s R w)
    (fr : Frozen F w c u) (old : WordSubset u b)
    (new : ∀ p q, Meets b p q → Meets u p q ∨ LateRank F w c (rank s.P.I (lo p)))
    (inc : Incidence s.P X Y u)
    (bottom : ∀ l : N M, TargetUsed w (cp (rankIndex s.P s.z) l) →
      read M (read M Y s.z) l.v = read M (read M Y₀ s.z) l.v)
    (paths : ∀ r m l, Meets w (cp r m) (cp r l) → IU4102.lim (rank s.P.I r) →
      ∀ d : N M, d < n → Meets b (slot s.P s.L s.W r (rawPath (rank s.P.I r) X m) d)
        (slot s.P s.L s.W r (rawPath (rank s.P.I r) Y l) d)) :
    Locks s.P s.L s.W X Y b n := by
  refine ⟨(fr.incidence old new).mpr inc,?_,?_⟩
  · intro r m l hit zero d _ x
    have a := fr.originalEntry new hit (fun ⟨_,pr⟩ => zero _ (IU4103.succMem pr))
    have idr := IU4103.emptyEq s.P.H zero s.zero
    have ar : active s.P r := by simpa only [lo_cp] using sh.2.2 _ _ a
    have loc : rankIndex s.P s.z = r := by rw [← idr]; exact rank_index_read ar
    have used : TargetUsed w (cp (rankIndex s.P s.z) l) := by rw [loc]; exact ⟨_,a⟩
    have tag : Pinned s.P w s.z m.v l.v := ⟨s.za,m,l,rfl,rfl,by rwa [loc]⟩
    have hx := (s.P.raw _).mpr move.source
    have hv := (s.P.raw _).mpr move.target
    rw [idr]
    apply (bottom_test_iff move.per hx hv move.acts (tag.moved hw) s.zero).symm.trans
    rw [digit_read hv s.za s.zero,digit_read hy s.za s.zero,bottom _ used]
  intro r m l hit li
  exact paths _ _ _ (fr.originalEntry new hit li.2) li

#print axioms Frozen.incidence
#print axioms Frozen.originalEntry
#print axioms frozenLocks
end IU4102Physical
