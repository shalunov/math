import IU4102Task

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
variable {θ F₀ t' u' v' h' S' J D p f B : M.obj}
variable {n₀ n₁ : N M}

variable {g : Start s}

/-- A completed extension of the actions supplies the tree conditions on the new word.
The requested parents and the bit tests supply the remaining locks. -/
theorem Demand.stageAppend (req : Demand g Y Z n₀ n₁ w v r l)
    (fit : FitsAt s.P s.L s.W g.D₀ Y n₀ w r m l)
    (act : Action s R) (ho : Holds s R (appendPair w (cp r m) (cp r l))) :
    Stage s.P s.L s.W g.D₀ Y n₀ (appendPair w (cp r m) (cp r l)) := by
  refine ⟨IU4101FreshScalar.closed_append_from_action act req.stage.left.1 req.ar ho ?_,
    append_locks req.stage.left.2 fit⟩
  intro i ia ii u ua n h b ah uh desc
  rw [lo_cp] at ii
  rw [hi_cp,← (active_read ii).1] at desc
  exact req.parents u ua n h b ah uh desc

#print axioms Demand.stageAppend

end IU4102Physical
