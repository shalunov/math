import IU4102MeldClosed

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
set_option maxHeartbeats 35000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
open IU4101LimitActualPath IU4101FrozenAncestors IU4101ClosedPathFreeze IU4101ContinuationDenseLean
open IU4101PhysicalFreeze IU4101TwoSortStage IU4101LimitLocation
open IU4102PreparedSplit IU4101CanonicalRawPoint IU4101Chart IU4101LookupPoolAlignment
variable {s : Setting M} {R T a b A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable {θ F₀ t' u' v' h' S' J p f B : M.obj}
variable {n₀ n₁ : N M}

open IU4101ActualAddressDepth IU4101OrderedTemporaryCompletion IU4101ConeSupport
variable {u p₀ p₁ p' q q' m' l' : N M}

abbrev Dock (s : Setting M) := Parent s.P.a s.L s.W s.P.I

theorem targetDock (sh : Shape s w) (pair : Meets w p₀ q) (ay : active s.P (lo q'))
    (par : Dock s q q') : ∃ x, Meets w x q' ∧ Dock s p₀ x := by
  have aq := targetRead sh pair
  have used : TargetUsed w (cp (rankIndex s.P (rank s.P.I (lo q))) (hi q)) := by
    rw [rank_index_read aq,IU4101DenseMixed.pair_split]
    exact ⟨_,pair⟩
  have hit := (targetParent sh (active_mem aq) used (j:=rank s.P.I (lo q'))
    (n:=hi q') par).1
  rw [rank_index_read ay,IU4101DenseMixed.pair_split] at hit
  obtain ⟨x,xq⟩ := hit
  exact ⟨_,xq,(sh.1.2.2 _ _ _ _ pair xq).mpr par⟩

/-- Reflect closure to the source using a genuine temporary completion
of the original word. -/
theorem sourceDock (sh : Shape s w) (pair : Meets w p₀ q) (ax : active s.P (lo p'))
    (par : Dock s p₀ p') : ∃ y, Meets w p' y ∧ Dock s q y := by
  obtain ⟨U,act,done⟩ := actual_temporary_completion s.trees sh
  have ap := sh.2.2 _ _ pair
  have pq := done _ _ pair _ (active_mem ap) ap
  obtain ⟨b,xb⟩ := act.defined (active_mem ax) (hi p').ok
  let n : N M := ⟨b,(act.types xb).2.2⟩
  let y := cp (lo p') n
  have eq : lo p₀ = lo q := sh.1.2.1 _ _ pair
  have ay : active s.P (lo y) := by rw [lo_cp]; exact ax
  have qy : Dock s q y := by
    unfold Dock Parent
    rw [← eq,lo_cp,hi_cp]
    exact (act.parent _ _ _ _ _ _ pq xb).mp par
  obtain ⟨a,ay',_⟩ := targetDock sh pair ay qy
  have same : lo a = lo p' := (sh.1.2.1 _ _ ay').trans (lo_cp _ _)
  have ab := done _ _ ay' _ (active_mem ax) (same.symm ▸ ax)
  rw [hi_cp] at ab
  have e := meldPairEq same (act.distinct ab xb)
  exact ⟨y,e ▸ ay',qy⟩

theorem Meld.sourceDock (ka : M.mem k s.P.a) (ar : Action s R) (at' : Action s T)
    (sh : Shape s w) (sv : Shape s v) (sw : Meld s k R T w v u)
    (pq : Meets u p₀ q) (ax : active s.P (lo p')) (par : Dock s p₀ p') :
    ∃ y, Meets u p' y ∧ Dock s q y := by
  rcases (sw.spec _ _).mp pq with h|⟨r,rq,pr⟩
  · obtain ⟨y,xy,qy⟩ := IU4102Physical.sourceDock sh h ax par
    exact ⟨y,meets_mono sw.pre xy,qy⟩
  have xk := (IU4103.ordMember s.trees.height ka).1 _ pr.below _ (s.trees.parentType par).1
  obtain ⟨z,zx⟩ := RelatedSlot.existsLeft ka at' ar xk
  have az : active s.P (lo z) := zx.eq.symm ▸ ax
  obtain ⟨y,zy,qy⟩ := IU4102Physical.sourceDock sv rq az ((pr.parents ar at' zx.rev).mp par)
  exact ⟨y,(sw.spec _ _).mpr (.inr ⟨z,zy,zx.rev⟩),qy⟩

#print axioms targetDock
#print axioms sourceDock
#print axioms Meld.sourceDock

end IU4102Physical
