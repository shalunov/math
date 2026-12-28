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

open IU4101RecordKeyFilter IU4101DualSuccessorPlacement
variable {H : M.obj} {low up downBits upBits : N M}

variable {g : Start s} {σ : M.obj}

def FreeExtra (s : Setting M) (w : N M) (j e : M.obj) (m : N M) : Prop :=
  ∀ t, Mark s w j t → ¬ InGroup e m.v t.v

theorem Layout.extraAction (F : Layout s) (ja : M.mem F.j s.P.a)
    (sh : Shape s w) (sv : Shape s v)
    (sw : ClassSwap M.omega s.P.a s.L s.W F.j F.e₀ n.v l.v a b σ)
    (fix : Secured s w F.j σ) :
    ∃ U T, F.Actions U T ∧ FixTargets s U w ∧ FixTargets s T v ∧ IU4102.rel U F.j n.v l.v := by
  obtain ⟨U,T,f,act,low,low',one,two,id'⟩ :=
    sw.extraJoint (c₀:=F.c₀) (c₁:=F.c₁) (p₀:=F.p₀) (p₁:=F.p₁) (q₀:=F.q₀) (q₁:=F.q₁) (e₁:=F.e₁)
      s.P.H s.trees s.zero s.allocation F.ki F.ij F.ka
  exact ⟨_,_,act,F.fixActiveRows sh act.left low one
      (fun _ _ _ => id' _ _) (fun _ _ _ => id' _ _) fix,
    F.fixActiveRows sv act.right low' two
      (fun _ _ _ => id' _ _) (fun _ _ _ => id' _ _) (fun _ _ _ => id' _ _),
    (ActiveRows.read act.left ja sw.per one.third _ _).mpr sw.move⟩

theorem placeExtra (req : Demand g Y Z n₀ n₁ w v r l) (atJ : rank s.P.I r = g.layout.j)
    (pair : g.Paired R T) (old : Holds s R w) (old' : Holds s T v)
    (fit : FitsAt s.P s.L s.W g.D₀ Y n₀ w r m l)
    (mn : IU4102.rel R g.layout.j m.v n.v)
    (sib : Siblings M.omega s.P.a s.L s.W g.layout.j n.v l.v)
    (free : InGroup g.layout.e₀ n.v l.v ∨
      (FreeExtra s w g.layout.j g.layout.e₀ n ∧ FreeExtra s w g.layout.j g.layout.e₀ l)) :
    Placed g Y Z n₀ n₁ w v r l := by
  have lab := g.layout.left.extra
  obtain ⟨a,na⟩ := IU4103.total lab.labels n.ok
  obtain ⟨b,lb⟩ := IU4103.total lab.labels l.ok
  obtain ⟨σ,sw⟩ := lab.swapAt s.P.H s.P.hw na lb sib
  have fixed : Secured s w g.layout.j σ := by
    intro x y used xy
    rcases free with ⟨u,nu,lu⟩|⟨fn',fl⟩
    · have same := (IU4103.unique lab.labels na nu).trans (IU4103.unique lab.labels lu lb)
      subst b
      apply sw.fixedSingle xy
      · intro eq
        exact fit.fresh ((marksByAction pair.1 req.stage.left.1 old req.ar atJ mn).mpr
          ((N.ext eq : x = n) ▸ used))
      · intro eq
        unfold Mark at used
        rw [← atJ,rank_index_read req.ar,show x = l from N.ext eq] at used
        exact req.fresh used
    exact sw.fixedMember na lb xy (fn' _ used) (fl _ used)
  obtain ⟨U,V,act,fu,fv,nl⟩ := g.layout.extraAction (atJ ▸ active_mem req.ar)
    req.stage.left.1 req.stage.right.1 sw fixed
  obtain ⟨R',T',pair',hw,hv⟩ := Start.Paired.amendLeft g (m:=m) (a:=n) (b:=l) (r:=r) pair
    req.stage.left.1 req.stage.right.1 old old' act fu fv (atJ.symm ▸ mn) (atJ.symm ▸ nl)
  exact ⟨_,_,append_pre _ _ _,reflPre _,⟨req.stageAppend fit pair'.1 hw,req.stage.right,
    g.layout.bookAbove req.stage.booked (atJ.symm ▸ IU4103.succMem g.layout.ij) req.ar,
    R',T',pair',hw,hv⟩,_,(meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)⟩

#print axioms Layout.extraAction
#print axioms placeExtra
end IU4102Physical
