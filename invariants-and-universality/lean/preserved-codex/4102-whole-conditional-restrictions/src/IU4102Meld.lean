import IU4102LowerPlacement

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

structure RelatedSlot (s : Setting M) (k R T : M.obj) (p t : N M) : Prop where
  eq : lo p = lo t
  below : M.mem (rank s.P.I (lo p)) k
  via : ∃ x : M.obj, IU4102.rel R (rank s.P.I (lo p)) (hi p).v x ∧
    IU4102.rel T (rank s.P.I (lo t)) (hi t).v x

structure Meld (s : Setting M) (k R T : M.obj) (w v u : N M) : Prop where
  pre : Pre w u
  spec : ∀ p q, Meets u p q ↔ Meets w p q ∨ ∃ t, Meets v t q ∧ RelatedSlot s k R T p t

def CompatibleBelow (s : Setting M) (k R T : M.obj) (w v : N M) :=
  ∀ p q p' q' : N M, Meets w p q → Meets v p' q' → M.mem (rank s.P.I (lo p)) k →
    M.mem (rank s.P.I (lo p')) k → (RelatedSlot s k R T p p' ↔ q = q')

variable {p₀' p₁' : N M}

theorem RelatedSlot.rev (r : RelatedSlot s k R T p₀' p₁') : RelatedSlot s k T R p₁' p₀' :=
  ⟨r.eq.symm,r.eq ▸ r.below,r.via.imp (fun _ e => e.symm)⟩

theorem CompatibleBelow.rev (r : CompatibleBelow s k R T w v) : CompatibleBelow s k T R v w :=
  fun _ _ _ _ h h' a b => ⟨fun e => ((r _ _ _ _ h' h b a).mp e.rev).symm,
    fun e => ((r _ _ _ _ h' h b a).mpr e.symm).rev⟩

end IU4102Physical
