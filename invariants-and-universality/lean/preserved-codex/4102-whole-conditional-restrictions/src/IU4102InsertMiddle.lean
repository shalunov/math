import IU4102InsertMiddleShared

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

/-- Place any requested rank immediately above the split. In the
untouched shared case, orient the joint swap so that the right-hand
member still has private letters for the remaining upper signs. -/
theorem insertMiddle (h : Batch M) (g : Start s) (_ad : IU4102.AD M.omega)
    (act : Actual s h D₀) (key : HiddenLookup h.table)
    (real' : g.Physical h d₀ d₁)
    (split : Private (bookOf s h) d₀ d₁ g.layout.k ∨ Private (bookOf s h) d₁ d₀ g.layout.k)
    (req : Demand g Y Z n₀ n₁ w v r l) (atI : rank s.P.I r = g.layout.i) :
    Placed g Y Z n₀ n₁ w v r l := by
  obtain ⟨b,lb⟩ := IU4103.total g.layout.left.classes.labels l.ok
  by_cases touched : Touched s w g.layout.i g.layout.p₀ b
  · exact insertMiddleTouched act key real' req atI lb touched
  by_cases common : Incident g.layout.q₀ b
  · obtain ⟨b',l',lb',bb,other⟩ := req.partner atI lb touched common
    rcases split with left|right
    · have ia : M.mem g.layout.i s.P.a := atI ▸ active_mem req.ar
      have fresh := mt (req.stage.booked.classes ia _ _ bb).mpr touched
      exact (insertMiddleShared (g:=g.turn) act key (g.physicalTurn h real') left
        other req atI lb' lb (sharedTurn bb) fresh).2
    exact (insertMiddleShared act key real' right req other atI lb lb' bb touched).1
  exact insertMiddleLocal act key real' req atI lb touched common

#print axioms insertMiddle

end IU4102Physical
