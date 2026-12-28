import IU4102MeldWord
import IU4102MeldDock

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

theorem Meld.targetDock (ka : M.mem k s.P.a) (ar : Action s R) (at' : Action s T)
    (sh : Shape s w) (sv : Shape s v) (sw : Meld s k R T w v u)
    (pq : Meets u p₀ q) (ay : active s.P (lo q')) (par : Dock s q q') :
    ∃ x, Meets u x q' ∧ Dock s p₀ x := by
  rcases (sw.spec _ _).mp pq with h|⟨r,rq,pr⟩
  · obtain ⟨x,xy,px⟩ := IU4102Physical.targetDock sh h ay par
    exact ⟨x,meets_mono sw.pre xy,px⟩
  obtain ⟨z,zy,rz⟩ := IU4102Physical.targetDock sv rq ay par
  have zk := (IU4103.ordMember s.trees.height ka).1 _ pr.rev.below _ (s.trees.parentType rz).1
  obtain ⟨x,xy,xz⟩ := sw.copy ka ar at' zy zk
  exact ⟨x,xy,(pr.parents ar at' xz).mpr rz⟩

theorem Meld.shape (ka : M.mem k s.P.a) (ar : Action s R) (at' : Action s T)
    (sh : Shape s w) (sv : Shape s v) (comp : CompatibleBelow s k R T w v)
    (sw : Meld s k R T w v u) : Shape s u := by
  have ok := sw.consistent ar at' sh sv comp
  refine ⟨⟨ok,fun _ _ h => (sw.tags sh sv h).1,?_⟩,sw.closed ka ar at' sh sv,
    fun _ _ h => (sw.tags sh sv h).2⟩
  intro p q x y pq xy
  obtain ⟨e,ax⟩ := sw.tags sh sv xy
  constructor
  · intro par
    obtain ⟨b,xb,qb⟩ := sw.sourceDock ka ar at' sh sv pq ax par
    exact (ok _ _ _ _ xb xy).mp rfl ▸ qb
  intro par
  have ay : active s.P (lo y) := e ▸ ax
  obtain ⟨a,ay',pa⟩ := sw.targetDock ka ar at' sh sv pq ay par
  exact (ok _ _ _ _ ay' xy).mpr rfl ▸ pa

theorem meldShape (ka : M.mem k s.P.a) (ar : Action s R) (at' : Action s T)
    (sh : Shape s w) (sv : Shape s v) (comp : CompatibleBelow s k R T w v) :
    ∃ u, Meld s k R T w v u ∧ Shape s u := by
  obtain ⟨u,sw⟩ := meldWord ar at' k w v
  exact ⟨u,sw,sw.shape ka ar at' sh sv comp⟩

#print axioms Meld.targetDock
#print axioms Meld.shape
#print axioms meldShape
#print axioms meldSync

end IU4102Physical
