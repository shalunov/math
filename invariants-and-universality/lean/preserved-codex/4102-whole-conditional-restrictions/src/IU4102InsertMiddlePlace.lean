import IU4102InsertMiddleSwap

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

variable {g : Start s} {m' n' l' : N M} {a' b' : M.obj}

theorem MiddleFit.place (req : Demand g Y Z n₀ n₁ w v r l)
    (atI : rank s.P.I r = g.layout.i) (pair : g.Paired R T)
    (old : Holds s R w) (old' : Holds s T v)
    (chosen : MiddleFit g Y n₀ w r l R a m n) (lb : IU4102.val g.layout.p₀ l.v b)
    (sib : Siblings M.omega s.P.a s.L s.W g.layout.i a b)
    (kind : (a = b ∧ Touched s w g.layout.i g.layout.p₀ b) ∨
      (¬ Touched s w g.layout.i g.layout.p₀ a ∧ ¬ Touched s w g.layout.i g.layout.p₀ b ∧
       ¬ Incident g.layout.q₀ a ∧ ¬ Incident g.layout.q₀ b)) :
    Placed g Y Z n₀ n₁ w v r l := by
  obtain ⟨σ,sw,fix⟩ := chosen.swap req atI pair.1 old lb sib
    (kind.imp And.left (fun h => ⟨h.1,h.2.1⟩))
  have rows : ∃ τ, MemberRows M.omega s.P.a s.L s.W g.layout.i
      g.layout.p₀ g.layout.p₁ g.layout.q₀ g.layout.q₁ σ τ ∧
      ∀ x y, IU4102.val τ x y → x = y :=
    kind.elim (fun h => sw.within s.P.H h.1) (fun h => sw.unshared s.P.H h.2.2.1 h.2.2.2)
  obtain ⟨τ,rows,id'⟩ := rows
  obtain ⟨U,V,act,fu,fv,one,_⟩ := g.layout.middleAction (atI ▸ active_mem req.ar)
    req.stage.left.1 req.stage.right.1 rows fix (fun _ _ _ => id' _ _)
  have done := Start.Paired.amendLeft g (m:=m) (a:=n) (b:=l) (r:=r) pair
    req.stage.left.1 req.stage.right.1 old old' act fu fv
    (atI.symm ▸ chosen.move) (atI.symm ▸ one _ _ sw.move)
  obtain ⟨R',T',pair',hw,hv⟩ := done
  exact ⟨_,_,append_pre _ _ _,reflPre _,⟨req.stageAppend chosen.fit pair'.1 hw,
    req.stage.right,g.layout.bookMiddleLeft req.stage.booked req.ar atI lb
      (kind.imp And.right (fun h => h.2.2.2)),R',T',pair',hw,hv⟩,_,
    (meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)⟩

theorem MiddleFit.placeBoth (req : Demand g Y Z n₀ n₁ w v r l)
    (other : Demand g.turn Z Y n₁ n₀ v w r l')
    (atI : rank s.P.I r = g.layout.i) (pair : g.Paired R T)
    (old : Holds s R w) (old' : Holds s T v)
    (chosen : MiddleFit g Y n₀ w r l R a m n)
    (second : MiddleFit g.turn Z n₁ v r l' T a' m' n')
    (lb : IU4102.val g.layout.p₀ l.v b) (lb' : IU4102.val g.layout.p₁ l'.v b')
    (aa : SharedIndex g.layout.q₀ g.layout.q₁ a a')
    (bb : SharedIndex g.layout.q₀ g.layout.q₁ b b')
    (sib : Siblings M.omega s.P.a s.L s.W g.layout.i a b)
    (na : ¬ Touched s w g.layout.i g.layout.p₀ a)
    (nb : ¬ Touched s w g.layout.i g.layout.p₀ b) :
    Placed g Y Z n₀ n₁ w v r l ∧ Placed g.turn Z Y n₁ n₀ v w r l' := by
  have ia : M.mem g.layout.i s.P.a := atI ▸ active_mem req.ar
  have book := req.stage.booked
  have sib' := (aa.sameParent g.layout.left.sharedClasses g.layout.right.sharedClasses).symm.trans
    (sib.trans (bb.sameParent g.layout.left.sharedClasses g.layout.right.sharedClasses))
  obtain ⟨σ,sw,fix⟩ := chosen.swap req atI pair.1 old lb sib (.inr ⟨na,nb⟩)
  obtain ⟨τ,sw',fix'⟩ := second.swap other atI pair.2.1 old' lb' sib'
    (.inr ⟨mt (book.classes ia _ _ aa).mpr na,mt (book.classes ia _ _ bb).mpr nb⟩)
  have rows := sw.shared g.layout.left.sharedClasses g.layout.right.sharedClasses aa bb sw'
  obtain ⟨U,V,act,fu,fv,one,two⟩ := g.layout.middleAction ia req.stage.left.1
    req.stage.right.1 rows fix fix'
  obtain ⟨R',T',pair',hw,hv⟩ := Start.Paired.amendBoth g (m:=m) (a:=n) (b:=l) (r:=r)
    (m':=m') (a':=n') (b':=l') pair req.stage.left.1 req.stage.right.1 old old' act fu fv
    (atI.symm ▸ chosen.move) (atI.symm ▸ one _ _ sw.move)
    (by rw [atI]; exact second.move) (atI.symm ▸ two _ _ sw'.move)
  have joint : MemberPair g.layout.p₀ g.layout.p₁ g.layout.q₀ g.layout.q₁ l.v l'.v :=
    ⟨_,_,lb,lb',bb⟩
  have stage : g.Ready Y Z n₀ n₁ (appendPair w (cp r m) (cp r l))
      (appendPair v (cp r m') (cp r l')) :=
    ⟨req.stageAppend chosen.fit pair'.1 hw,other.stageAppend second.fit pair'.2.1 hv,
      g.layout.bookMiddleBoth book req.ar atI joint,R',T',pair',hw,hv⟩
  exact ⟨⟨_,_,append_pre _ _ _,append_pre _ _ _,stage,_,
    (meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)⟩,
    ⟨_,_,append_pre _ _ _,append_pre _ _ _,g.turnReady stage,_,
    (meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)⟩⟩

#print axioms MiddleFit.place
#print axioms MiddleFit.placeBoth

end IU4102Physical
