import IU4102InsertMiddleBook
import IU4102SaturateClosure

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

open IU4101ActualAddressDepth IU4101AddressedFreshMatch
variable {g : Start s} {l' : N M}

theorem Demand.counterParents (req : Demand g Y Z n₀ n₁ w v r l)
    (link : g.layout.turn.Counterpart (cp r l') (cp r l)) :
    IU4101AddressedFreshMatch.Covered s.P s.L s.W v r l' := by
  intro u ua d h b ah uh desc
  rcases descend_cases s.trees ua uh desc with less|⟨eq,sb⟩
  · obtain ⟨hk,copy⟩ := g.layout.turn.counterAncestor link
      (by rw [lo_cp]; exact req.ar) ua uh
      (by rw [lo_cp,hi_cp]; exact desc) (by rw [lo_cp]; exact less)
    rw [lo_cp,hi_cp] at copy
    rcases req.parents u ua d h b ah uh copy with e|hit
    · have same := (cp_inj e).1
      rw [← same,depth_read s.trees ua uh] at less
      exact (ne_of_lt less rfl).elim
    exact .inr ((req.stage.booked.below _ (by rw [lo_cp]; exact hk)).mp hit)
  have same : r = h := N.ext (IU4103.unique s.P.index (eq ▸ req.ar) ah)
  rw [← same,← sb]
  exact .inl rfl

theorem Demand.partner (req : Demand g Y Z n₀ n₁ w v r l)
    (atI : rank s.P.I r = g.layout.i)
    (lb : IU4102.val g.layout.p₀ l.v b) (free : ¬ Touched s w g.layout.i g.layout.p₀ b)
    (common : Incident g.layout.q₀ b) :
    ∃ b', ∃ (l' : N M), IU4102.val g.layout.p₁ l'.v b' ∧ SharedIndex g.layout.q₀ g.layout.q₁ b b' ∧
      Demand g.turn Z Y n₁ n₀ v w r l' := by
  obtain ⟨u,ub⟩ := common
  obtain ⟨b',ub'⟩ := IU4103.total g.layout.right.sharedClasses.labels
    (IU4103.typed g.layout.left.sharedClasses.labels ub).1
  obtain ⟨n,nb'⟩ := g.layout.right.classes.covers b'
    (IU4103.typed g.layout.right.sharedClasses.labels ub').2
  let l' : N M := ⟨n,(IU4103.typed g.layout.right.classes.labels nb').1⟩
  have bb : SharedIndex g.layout.q₀ g.layout.q₁ b b' := ⟨u,ub,ub'⟩
  refine ⟨_,l',nb',bb,req.zx,req.yx,g.layout.turnTyped req.typed,g.turnReady req.stage,
    req.ar,?_,req.counterParents ?_,?_⟩
  · intro used
    apply free
    apply (req.stage.booked.classes (atI ▸ active_mem req.ar) _ _ bb).mpr
    exact ⟨l',by unfold Mark; rw [← atI,rank_index_read req.ar]; exact used,nb'⟩
  · unfold Layout.Counterpart
    rw [lo_cp,lo_cp,hi_cp,hi_cp]
    exact ⟨rfl,.inr (.inr ⟨atI,_,_,nb',lb,sharedTurn bb⟩)⟩
  intro li
  rw [atI] at li
  exact (li.2 ⟨_,g.layout.ki⟩).elim

#print axioms Demand.counterParents
#print axioms Demand.partner

end IU4102Physical
