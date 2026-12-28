import IU4102LowerSlot
import IU4102SplitImage
import IU4102InsertMiddleStage
import IU4102ContinuingShape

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
variable {g : Start s} {m' : N M}

theorem belowCell (same : RawBelow Y Z k) (ik : M.mem i k) (x y : M.obj) :
    IU4102.rel Y i x y ↔ IU4102.rel Z i x y :=
  exists_congr fun _ => and_congr (same _ ik _) Iff.rfl

theorem Demand.otherBelow (req : Demand g Y Z n n w v r l)
    (rk : M.mem (rank s.P.I r) g.layout.k) : Demand g.turn Z Y n n v w r l := by
  have same := req.stage.booked.below
  have shr (q : N M) (qr : M.mem (rank s.P.I (lo q)) (rank s.P.I r)) :
      TargetUsed w q ↔ TargetUsed v q :=
    same q ((IU4103.ordMember s.trees.height g.layout.ka).1 _ rk _ qr)
  refine ⟨req.zx,req.yx,g.layout.turnTyped req.typed,g.turnReady req.stage,req.ar,
    mt (same (cp r l) (by rwa [lo_cp])).mpr req.fresh,?_,
    pairedRungs req.yx req.zx req.ar (belowCell req.typed.1 rk _) shr req.rungs⟩
  intro z za a j b aj zj desc
  rcases req.parents z za a j b aj zj desc with eq|hit
  · exact .inl eq
  right
  apply (same _ _).mp hit
  rw [lo_cp]
  obtain ⟨d,di,nd,_⟩ := desc
  rcases nd with eq|less
  · subst d
    exact (ladderRankUnique s.trees.ladders di zj) ▸ rk
  exact (IU4103.ordMember s.trees.height g.layout.ka).1 _ rk _ (ladderStrict s.trees.ladders di zj less)

theorem Layout.bookLower (F : Layout s) (old : F.Booked w v)
    (rk : M.mem (rank s.P.I r) F.k) :
    F.Booked (appendPair w (cp r m) (cp r l)) (appendPair v (cp r m') (cp r l)) := by
  have kdiff : F.k ≠ rank s.P.I r := fun e => IU4101.irref s.P.H _ (e ▸ rk)
  have idiff : F.i ≠ rank s.P.I r := fun e =>
    IU4101.irref s.P.H _ ((IU4103.ordMember s.trees.height F.ka).1 _ rk _
      (show M.mem F.k (rank s.P.I r) from e ▸ IU4103.succMem F.ki))
  have both : SameLower s F.k w v := old.below
  exact ⟨both.both _ _ _,fun _ _ sh =>
    (markOffRank s F.ka kdiff).trans ((old.shared _ _ sh).trans (markOffRank s F.ka kdiff).symm),
    fun ia _ _ sh => (touchedOffRank s ia idiff).trans ((old.classes ia _ _ sh).trans
      (touchedOffRank s ia idiff).symm)⟩

theorem nextRank (v : M.obj) : IU4102.succ v (M.succ v) := by
  intro x
  change M.mem x (M.sUnion (M.pair v (M.pair v v))) ↔ M.mem x v ∨ x = v
  rw [M.union_spec]
  constructor
  · rintro ⟨a,ha,hx⟩
    rcases (M.pair_spec _ _ _).mp ha with rfl|rfl
    · exact .inl hx
    exact .inr (((M.pair_spec _ _ _).mp hx).elim id id)
  rintro (hx|rfl)
  · exact ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),hx⟩
  exact ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),(M.pair_spec _ _ _).mpr (.inl rfl)⟩
end IU4102Physical
