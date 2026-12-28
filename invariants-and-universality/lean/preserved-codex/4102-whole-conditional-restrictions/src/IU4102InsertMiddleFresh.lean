import IU4102InsertMiddleChoose
import IU4102HiddenKeyFilter
import IU4102NewClassMoved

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

variable {g : Start s} {h : Batch M} {F : Layout s}

theorem classIncident {p q : M.obj} (gp : IU4103.maps p M.omega M.omega)
    (ma : IU4102.val p m.v a) : MemberPair p p q q m.v m.v ↔ Incident q a := by
  constructor
  · rintro ⟨b,c,mb,_,u,ub,_⟩
    exact ⟨u,IU4103.unique gp mb ma ▸ ub⟩
  rintro ⟨u,ua⟩
  exact ⟨a,a,ma,ma,u,ua,ua⟩

theorem newClass (act : Actual s h D₀) (req : Demand g Y Z n₀ n₁ w v r l)
    (atI : rank s.P.I r = g.layout.i)
    (base : g.layout.Based h d₀ d₁ R T Y₀ Y₁) (lb : IU4102.val g.layout.p₀ l.v b) :
    ∃ a, ∃ n : N M,
      IU4102.val g.layout.p₀ n.v a ∧
      Siblings M.omega s.P.a s.L s.W g.layout.i a b ∧
      ¬ Touched s w g.layout.i g.layout.p₀ a ∧
      CommonBits g.layout w Y₀ Y n l ∧
      (¬ Private (bookOf s h) d₀ d₁ g.layout.k → UpperBits g.layout w Y₀ Y n l) ∧
      (Incident g.layout.q₀ a ↔ Incident g.layout.q₀ b) ∧
      (Incident g.layout.q₀ b → ∃ a', ∃ n' : N M,
        IU4102.val g.layout.p₁ n'.v a' ∧ SharedIndex g.layout.q₀ g.layout.q₁ a a' ∧
        ¬ Touched s v g.layout.i g.layout.p₁ a') := by
  let F := g.layout
  have ia : M.mem F.i s.P.a := atI ▸ active_mem req.ar
  let common := Incident F.q₀ b
  let need := ¬ Private (bookOf s h) d₀ d₁ F.k
  have gp := base.left.classes.labels
  obtain ⟨low,up,db,ub,lower,distinctL,upper,distinctU,result⟩ := filtered_targets s w l
    F.k F.i F.j F.c₀ F.e₀ F.p₀ F.q₀ Y common need
    (classIncident gp lb) req.typed.2.2.2.2.2.1 base.left.extra.labels
  have kind : ¬ common → LocalOnly s h d₀ d₁ F.k F.i := by
    intro neg
    apply Classical.byContradiction
    exact fun no => neg (base.left.sharedClasses.limited no _ (IU4103.typed gp lb).2)
  obtain ⟨n,sib,free,signs,test,partner⟩ := base.produce s h act ia F.ki F.ij
    common kind lower distinctL (fun x hx => ⟨(upper x hx).1,fun _ => (upper x hx).2⟩)
    distinctU l db ub 0 (cp w v)
  obtain ⟨down,above⟩ := result _ _ signs base.typed.2.2.2.2.2.1 test
  obtain ⟨a,na⟩ := IU4103.total gp n.ok
  refine ⟨a,n,na,(F.left.classes.parent _ _ na).symm.trans
    (sib.symm.trans (F.left.classes.parent _ _ lb)),?_,down,fun no x mark ja =>
      above x mark ja no,((classIncident gp na).symm.trans test),?_⟩
  · rintro ⟨x,mk,xa⟩
    exact free x (ll (marked_le mk) (cpL _ _)) ⟨_,na,xa⟩
  intro yes
  obtain ⟨n',⟨c,a',nc,na',ca'⟩,free',_⟩ := partner yes
  cases IU4103.unique gp na nc
  refine ⟨a',n',na',ca',?_⟩
  rintro ⟨y,mk,ya'⟩
  exact free' y (ll (marked_le mk) (cpR _ _)) ⟨_,na',ya'⟩

#print axioms classIncident
#print axioms newClass

end IU4102Physical
