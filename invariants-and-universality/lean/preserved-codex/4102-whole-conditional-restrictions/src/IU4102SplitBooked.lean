import IU4102SplitRepair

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
variable {l' m' b₀ b₁ : N M}

variable (F : Layout s)

private theorem markChange (eq : rankIndex s.P k = r) :
    Mark s (appendPair w (cp r m) (cp r l)) k n ↔ Mark s w k n ∨ n = l := by
  unfold Mark
  rw [eq]
  constructor
  · rintro ⟨p,h⟩
    rcases (meets_append _ _ _ _ _).mp h with old|⟨_,change'⟩
    · exact .inl ⟨p,old⟩
    exact .inr (cp_inj change').2
  rintro (old|rfl)
  · exact use_mono (append_pre _ _ _) old
  exact ⟨_,(meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)⟩

private theorem earlierDiff {q : N M} (rk : rank s.P.I r = F.k)
    (lt : M.mem (rank s.P.I (lo q)) F.k) : rank s.P.I (lo q) ≠ rank s.P.I r :=
  fun eq => IU4101.irref s.P.H _ ((eq.trans rk) ▸ lt)

private theorem laterDiff (rk : rank s.P.I r = F.k) : F.i ≠ rank s.P.I r :=
  fun eq => no_loop F.k ((eq.trans rk) ▸ F.ki)

theorem Layout.bookPrivate (old : F.Booked w v) (ar : active s.P r)
    (rk : rank s.P.I r = F.k) (priv : ¬ Incident F.c₀ l.v) :
    F.Booked (appendPair w (cp r m) (cp r l)) v := by
  have eq : rankIndex s.P F.k = r := by rw [← rk,rank_index_read ar]
  refine ⟨fun q lt => (sameOffRank s (earlierDiff F rk lt)).trans (old.below _ lt),?_,
    fun ia _ _ sh => (touchedOffRank s ia (laterDiff F rk)).trans (old.classes ia _ _ sh)⟩
  intro a b ab
  rw [markChange eq,old.shared a b ab]
  exact or_iff_left (fun same => by
    obtain ⟨t,ta,_⟩ := ab
    exact priv ⟨t,same ▸ ta⟩)

theorem Layout.bookCommon (old : F.Booked w v) (ar : active s.P r)
    (rk : rank s.P.I r = F.k) (both : SharedIndex F.c₀ F.c₁ l.v l'.v) :
    F.Booked (appendPair w (cp r m) (cp r l)) (appendPair v (cp r m') (cp r l')) := by
  have eq : rankIndex s.P F.k = r := by rw [← rk,rank_index_read ar]
  refine ⟨?_,?_,?_⟩
  · intro q lt
    rw [sameOffRank s (earlierDiff F rk lt),sameOffRank s (earlierDiff F rk lt),old.below q lt]
  · intro a b ab
    rw [markChange eq,markChange eq,old.shared a b ab]
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · rintro rfl
      exact N.ext (SharedIndex.fixedLeft F.right.common.labels F.left.common.single
        (sharedTurn ab) (sharedTurn both))
    rintro rfl
    exact N.ext (SharedIndex.fixedLeft F.left.common.labels F.right.common.single ab both)
  intro ia x y h
  rw [touchedOffRank s ia (laterDiff F rk),touchedOffRank s ia (laterDiff F rk),old.classes ia x y h]

#print axioms Layout.bookCommon
#print axioms Layout.bookPrivate
end IU4102Physical
