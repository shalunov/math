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

theorem insertLower (h : Batch M) (g : Start s) (ad : IU4102.AD M.omega)
    (act : Actual s h D₀) (real' : g.Physical h d₀ d₁)
    (req : Demand g Y Z n n w v r l) (rk : M.mem (rank s.P.I r) g.layout.k) :
    Placed g Y Z n n w v r l := by
  have sh := req.stage.left.1
  have sv := req.stage.right.1
  obtain ⟨R,T,pair,hw,hv⟩ := req.stage.done
  obtain ⟨Y₀,Y₁,base⟩ := g.realized h real' pair
  have o := IU4103.ordMember s.trees.height g.layout.ka
  have e := earlier s h act base.split.prior.left base.split.prior.right
    (active_mem req.ar) (fun j jr => base.split.prior.below j (o.1 _ rk _ jr))
  have ri := nextRank (M:=M) (rank s.P.I r)
  have upper := lowerUpper s h (l:=l) act g.layout base req.typed sh sv hw hv rk ri
  obtain ⟨b₀,_,anchor⟩ := ordinarySlot h g act real' req
  obtain ⟨m,m',sib,view,_,fit,up⟩ := splitWithDemand s h act e ri req.yx sh sv req.ar upper
    (empty_over s _ _ _) req.rungs b₀
  rw [← real'.1] at fit
  rw [← real'.2.1] at up
  obtain ⟨a,ma,unused,al⟩ := splitSiblingImage sh pair.1 hw req.ar req.fresh anchor sib fit.fresh
  obtain ⟨b,mb⟩ := pair.2.1.defined (active_mem req.ar) m'.ok
  cases AlignedLower s h act base.split rk ma mb view
  have both := req.stage.booked.below
  have fresh' := (splitImageFresh sv pair.2.1 hv req.ar mb).mpr
    (mt (both _ (by rw [lo_cp]; exact rk)).mpr unused)
  obtain ⟨mx,mz⟩ := originalMoves h g real' pair base
  have fit' := transferRight req.yx req.zx sh sv hw hv req.ar mx mz ma mb
    (belowCell base.split.below rk _) (belowCell req.typed.1 rk _)
    (fun q qr => both q (o.1 _ rk _ qr)) fresh' fit up
  obtain ⟨B,C,rep,fix,fix',ab,ab'⟩ := g.layout.lowerRepair ad sh sv both rk al
    (by rwa [rank_index_read req.ar]) (by rw [rank_index_read req.ar]; exact req.fresh)
  obtain ⟨_,_,p,u,v⟩ := Start.Paired.amendBoth g pair sh sv hw hv rep fix fix' ma ab mb ab'
  exact ⟨_,_,append_pre _ _ _,append_pre _ _ _,⟨req.stageAppend fit p.1 u,
    (req.otherBelow rk).stageAppend fit' p.2.1 v,
    g.layout.bookLower req.stage.booked rk,_,_,p,u,v⟩,_,
    (meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)⟩

#print axioms insertLower
end IU4102Physical
