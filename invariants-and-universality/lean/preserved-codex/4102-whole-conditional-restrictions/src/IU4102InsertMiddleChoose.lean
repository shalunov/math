import IU4102InsertMiddleBits
import IU4102HiddenKeyFits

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

variable {g : Start s} {h : Batch M} {F : Layout s} {p' q : N M}

theorem incidentSlotAt (act : Actual s h D₀) (base : F.Based h d₀ d₁ R T Y₀ Y₁)
    (rel : IU4102.rel R F.k m.v n.v)
    (ok : Over s (shared (bookOf s h) d₀ d₁ F.k) d₀ F.k
      (hi (term (bookOf s h) d₀ F.k m))) : Incident F.c₀ n.v := by
  obtain ⟨l,view⟩ := ((side s h act base.split.prior).exactWord m).mpr ok
  obtain ⟨y,ly⟩ := base.split.right.per.defined F.ka l.ok
  obtain ⟨u,un,_⟩ := (base.split.exactView m l _ _ rel ly).mpr view
  exact ⟨_,un⟩

theorem CommonBits.read (bits : CommonBits F w Y₀ Y n l)
    (mv : Move s R D Y₀) (sh : Shape s w) (old : Holds s R w)
    (mn : IU4102.rel R F.i m.v n.v) (hit : Meets w p' q)
    (rk : rank s.P.I (lo p') = F.k) (yes : Incident F.c₀ (hi q).v) :
    RawTest D F.i m.v (hi p').v (0 : N M).v ↔ RawTest Y F.i l.v (hi q).v (0 : N M).v :=
  (middleMoveBit mv F.ki mn (splitHold sh old hit rk)).trans
    ((bits _ (middleMark sh hit rk) yes).trans (middleLink F.ki).symm)

theorem CommonBits.singleton (req : Demand g Y Z n₀ n₁ w v r l)
    (atI : rank s.P.I r = g.layout.i) (real' : g.Physical h d₀ d₁)
    (old : Holds s R w) (base : g.layout.Based h d₀ d₁ R T Y₀ Y₁)
    (one : ¬ Private (bookOf s h) d₀ d₁ g.layout.k)
    (na : IU4102.val g.layout.p₀ n.v a)
    (bits : CommonBits g.layout w Y₀ Y n l)
    (up : UpperBits g.layout w Y₀ Y n l) (fresh : ¬ Touched s w g.layout.i g.layout.p₀ a) :
    ∃ m n : N M, MiddleFit g Y n₀ w r l R a m n := by
  have ia : M.mem g.layout.i s.P.a := atI ▸ active_mem req.ar
  have mv := base.split.left
  have ki := g.layout.ki
  have ij := g.layout.ij
  have sh := req.stage.left.1
  obtain ⟨x,xn⟩ := mv.per.ontoAt ia n.ok
  let m : N M := ⟨x,(mv.per.types xn).2.1⟩
  have mn : IU4102.rel R g.layout.i m.v n.v := xn
  refine ⟨m,n,⟨?_,mn,na⟩⟩
  rw [real'.1]
  constructor
  · intro hm
    exact fresh ⟨n,(marksByAction mv.per sh old req.ar atI mn).mp hm,na⟩
  · rw [atI]
    intro p q hit pr
    exact bits.read mv sh old mn hit (IU4101.succUniq s.P.H pr ki)
      (base.left.common.limited one _ (hi q).ok)
  · rw [atI]
    intro p q hit pr
    have eq := IU4103.succEq s.P.H pr ij
    have ja := eq ▸ active_mem (sh.2.2 _ _ hit)
    rw [eq]
    exact (middleMoveBit mv ij (splitHold sh old hit eq) mn).trans
      ((up _ (middleMark sh hit eq) ja).trans (middleLink ij).symm)
  · rw [atI]
    exact fun z => (z _ (IU4103.succMem ki)).elim
  rw [atI]
  exact fun li => (li.2 ⟨_,ki⟩).elim

theorem CommonBits.multiple (act : Actual s h D₀) (key : HiddenLookup h.table)
    (req : Demand g Y Z n₀ n₁ w v r l)
    (atI : rank s.P.I r = g.layout.i) (real' : g.Physical h d₀ d₁)
    (old : Holds s R w) (base : g.layout.Based h d₀ d₁ R T Y₀ Y₁)
    (priv : Private (bookOf s h) d₀ d₁ g.layout.k)
    (na : IU4102.val g.layout.p₀ n.v a)
    (bits : CommonBits g.layout w Y₀ Y n l) :
    ∃ m n : N M, MiddleFit g Y n₀ w r l R a m n := by
  have ia : M.mem g.layout.i s.P.a := atI ▸ active_mem req.ar
  have mv := base.split.left
  have ki := g.layout.ki
  have sh := req.stage.left.1
  obtain ⟨x,xn⟩ := mv.per.ontoAt ia n.ok
  let m : N M := ⟨x,(mv.per.types xn).2.1⟩
  let H := shared (bookOf s h) d₀ d₁ g.layout.k
  obtain ⟨z,good,bad⟩ := priv
  obtain ⟨m',_,eq,free,down,up⟩ :=
    hidden_fits s h act key base.split.prior.left sh ia ki (H:=H)
      (fun _ hx => ((shared_iff _ _ _ _ _).mp hx).1)
      ⟨z,good,fun hx => bad ((shared_iff _ _ _ _ _).mp hx).2⟩ Y m l
  obtain ⟨y,my⟩ := mv.per.defined ia m'.ok
  let n' : N M := ⟨y,(mv.per.types my).2.2⟩
  have group := (base.classes.exactLeft m m' _ _ xn my).mpr eq
  obtain ⟨b,nb,yb⟩ := group
  cases IU4103.unique base.left.classes.labels na nb
  have copy : CommonBits g.layout w Y₀ Y n' l := by
    intro j marked yes
    obtain ⟨u,uj⟩ := yes
    exact (base.typed.2.2.1 _ _ _ ⟨_,yb,na⟩ ⟨u,uj,uj⟩).trans (bits j marked ⟨u,uj⟩)
  refine ⟨m',n',⟨?_,my,yb⟩⟩
  rw [real'.1]
  constructor
  · rwa [← atI,rank_index_read req.ar] at free
  · rw [atI]
    intro p q hit pr
    have rk := IU4101.succUniq s.P.H pr ki
    by_cases on : Over s H d₀ g.layout.k (hi (term (bookOf s h) d₀ g.layout.k (hi p)))
    · exact copy.read mv sh old my hit rk (incidentSlotAt act base (splitHold sh old hit rk) on)
    exact down p q hit pr on
  · rw [atI]
    exact up
  · rw [atI]
    exact fun z => (z _ (IU4103.succMem ki)).elim
  rw [atI]
  exact fun li => (li.2 ⟨_,ki⟩).elim

#print axioms incidentSlotAt
#print axioms CommonBits.read
#print axioms CommonBits.singleton
#print axioms CommonBits.multiple

end IU4102Physical
