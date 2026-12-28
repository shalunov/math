import IU4102MeldSlots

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

theorem Meld.tags (sh : Shape s w) (sv : Shape s v) (sw : Meld s k R T w v u)
    (hit : Meets u p₀ q) : lo p₀ = lo q ∧ active s.P (lo p₀) := by
  rcases (sw.spec _ _).mp hit with a|⟨b,bq,rel⟩
  · exact ⟨sh.1.2.1 _ _ a,sh.2.2 _ _ a⟩
  rw [rel.eq]
  exact ⟨sv.1.2.1 _ _ bq,sv.2.2 _ _ bq⟩

theorem Meld.consistent (ar : Action s R) (at' : Action s T)
    (sh : Shape s w) (sv : Shape s v) (comp : CompatibleBelow s k R T w v)
    (sw : Meld s k R T w v u) : Consistent u := by
  have mixed {a b x y z : N M} (ab : Meets w a b) (xy : Meets v x y)
      (rel : RelatedSlot s k R T z x) : a = z ↔ b = y := by
    have xk := rel.rev.below
    constructor
    · intro eq
      subst a
      exact (comp _ _ _ _ ab xy rel.below xk).mp rel
    intro eq
    have same : lo a = lo x :=
      (show lo a = lo b from sh.1.2.1 _ _ ab).trans ((congrArg lo eq).trans
        (show lo x = lo y from sv.1.2.1 _ _ xy).symm)
    have ax := (comp _ _ _ _ ab xy (by rwa [same]) xk).mpr eq
    exact ax.unique ar at' rel
  intro x y z b xy zb
  rcases (sw.spec _ _).mp xy with old|⟨p,hp,px⟩ <;>
    rcases (sw.spec _ _).mp zb with prior|⟨r,hr,rz⟩
  · exact sh.1.1 _ _ _ _ old prior
  · exact mixed old hr rz
  · exact (eq_comm.trans (mixed prior hp px)).trans eq_comm
  rw [← sv.1.1 _ _ _ _ hp hr]
  constructor
  · rintro rfl
    exact px.rev.unique at' ar rz.rev
  rintro rfl
  exact px.unique ar at' rz

theorem Meld.closed (ka : M.mem k s.P.a) (ar : Action s R) (at' : Action s T)
    (sh : Shape s w) (sv : Shape s v) (sw : Meld s k R T w v u) :
    TargetClosed s.P s.L s.W u := by
  intro x y hit i ia ip z za n j b aj zj desc
  rcases (sw.spec _ _).mp hit with old|⟨r,ry,xr⟩
  · exact use_mono sw.pre (sh.2.1 _ _ old i ia ip z za n j b aj zj desc)
  have lt : M.mem (rank s.P.I j) k := by
    obtain ⟨d,di,nd,_⟩ := desc
    have ik : M.mem i k := (active_read (P:=s.P) ip).1 ▸ xr.below
    rcases nd with eq|less
    · subst d
      exact (ladderRankUnique s.trees.ladders di zj) ▸ ik
    exact (IU4103.ordMember s.trees.height ka).1 _ ik _
      (ladderStrict s.trees.ladders di zj less)
  rw [xr.eq] at ip
  obtain ⟨a,ab⟩ := sv.2.1 _ _ ry i ia ip z za n j b aj zj desc
  have ak : M.mem (rank s.P.I (lo a)) k := by
    rw [show lo a = _ from sv.1.2.1 _ _ ab,lo_cp]
    exact lt
  obtain ⟨p,pb,_⟩ := sw.copy ka ar at' ab ak
  exact ⟨p,pb⟩

#print axioms Meld.consistent
#print axioms Meld.closed

end IU4102Physical
