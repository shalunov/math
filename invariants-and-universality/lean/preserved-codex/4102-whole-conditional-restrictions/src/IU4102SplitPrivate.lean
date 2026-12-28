import IU4102SplitImage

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

open IU4101MarkerSpine
variable (h : Batch M) (g : Start s)

theorem insertPrivate (act : Actual s h D₀) (real' : g.Physical h d₀ d₁)
    (req : Demand g Y Z n₀ n₁ w v r l) (atK : rank s.P.I r = g.layout.k)
    (no : ¬ Incident g.layout.c₀ l.v) : Placed g Y Z n₀ n₁ w v r l := by
  obtain ⟨j,_,shape⟩ := ordinarySlot h g act real' req
  obtain ⟨R,T,pair,hw,hv⟩ := req.stage.done
  obtain ⟨Y₀,Y₁,base⟩ := g.realized h real' pair
  let F := g.layout
  have prv : Private (bookOf s h) d₀ d₁ F.k :=
    byContradiction fun neg => no (base.split.first.limited neg l.v l.ok)
  obtain ⟨x,hx,nx⟩ := prv
  obtain ⟨u,ux⟩ := (alphabet_members _ _ _ _ _ _ _).mp hx
  have idx : rankIndex s.P F.k = r := by rw [← atK,rank_index_read req.ar]
  have self : shared (bookOf s h) d₀ d₀ F.k = alphabet (bookOf s h) d₀ F.k :=
    M.ext _ _ fun x => (shared_iff _ _ _ _ x).trans ⟨And.left,fun h => ⟨h,h⟩⟩
  have hd := base.split.prior.left
  have pk : IU4102.succ (rank s.P.I r) F.i := by rw [atK]; exact F.ki
  have e := earlier s h act hd hd (active_mem req.ar) (fun _ _ => rfl)
  have extra : Over s (shared (bookOf s h) d₀ d₀ (rank s.P.I r)) d₀ (rank s.P.I r) (single u) := by
    rw [atK,self]
    exact over_alphabet s h _ _ _
  have demand : UpperDemand s d₀ d₀ (rank s.P.I r) F.i (shared (bookOf s h) d₀ d₀ (rank s.P.I r))
      w w Y Y l l := by
    rw [atK,self]
    exact F.privateUpper h act hd req.stage.left.1 _ _
  obtain ⟨m,_,sib,_,contains,fit,_⟩ := splitWithDemand s h act e pk req.yx req.stage.left.1
    req.stage.left.1 req.ar demand extra req.rungs j
  obtain ⟨a,ma,ua,al⟩ := splitSiblingImage req.stage.left.1 pair.1 hw req.ar req.fresh shape sib fit.fresh
  rw [atK] at ma al contains
  have pa : ¬ Incident F.c₀ a.v := by
    rintro ⟨c,ca⟩
    obtain ⟨b,cb⟩ := IU4103.total base.split.second.labels (IU4103.typed base.split.first.labels ca).1
    obtain ⟨n,nb⟩ := pair.2.1.ontoAt F.ka (IU4103.typed base.split.second.labels cb).2
    let t : N M := ⟨n,(pair.2.1.types nb).2.1⟩
    have view := (base.split.exactView m t _ _ ma nb).mp ⟨_,ca,cb⟩
    have seen := (onShared_iff _).mp (same_onShared _ view)
    have hit := contains _ (occurs_single s u)
    rw [← idx] at hit
    obtain ⟨o,ho,eq⟩ := hit
    apply nx
    rw [ux.trans eq.symm]
    exact seen o ho
  obtain ⟨B,C,repair,fix,fix',ab⟩ := F.privateRepair req.stage.left.1 req.stage.right.1 al
    (by unfold Mark; rw [idx]; exact ua) (by unfold Mark; rw [idx]; exact req.fresh) pa no
  have done := Start.Paired.amendLeft g pair req.stage.left.1 req.stage.right.1 hw hv repair fix fix'
    (r:=r) (m:=m) (a:=a) (b:=l) (by rw [atK]; exact ma) (by rw [atK]; exact ab)
  obtain ⟨R',T',pair',hw',hv'⟩ := done
  exact ⟨_,_,append_pre _ _ _,reflPre _,⟨req.stageAppend (real'.1.symm ▸ fit) pair'.1 hw',
    req.stage.right,F.bookPrivate req.stage.booked req.ar atK no,_,_,pair',hw',hv'⟩,_,
    (meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)⟩

#print axioms insertPrivate
end IU4102Physical
