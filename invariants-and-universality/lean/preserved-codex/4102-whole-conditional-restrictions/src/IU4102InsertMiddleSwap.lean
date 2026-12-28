import IU4102InsertMiddleBook
import IU4102RowRepairActive
import IU4102SwapClassPatch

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

variable {g : Start s} {σ τ : M.obj} {m' n' l' : N M} {a' b' : M.obj}

theorem marksByAction (act : Action s R) (sh : Shape s w) (old : Holds s R w)
    (ar : active s.P r) (ri : rank s.P.I r = i) (mn : IU4102.rel R i m.v n.v) :
    SourceUsed w (cp r m) ↔ Mark s w i n := by
  have ri' : rankIndex s.P i = r := by rw [← ri,rank_index_read ar]
  unfold Mark
  rw [ri']
  subst i
  constructor
  · rintro ⟨q,pq⟩
    have u := old _ _ pq _ (active_mem ar) (by rw [lo_cp]; exact ar)
    rw [hi_cp] at u
    have eq : lo q = r := (sh.1.2.1 _ _ pq).symm.trans (lo_cp _ _)
    have same : q = cp r n := (IU4101DenseMixed.pair_split q).symm.trans (by
      rw [eq,show hi q = n from N.ext (act.single u mn)])
    exact ⟨_,same ▸ pq⟩
  · rintro ⟨p,pq⟩
    have eq : lo p = r := (sh.1.2.1 _ _ pq).trans (lo_cp _ _)
    have u := old _ _ pq _ (active_mem ar) (eq.symm ▸ ar)
    rw [hi_cp] at u
    have same : p = cp r m := (IU4101DenseMixed.pair_split p).symm.trans (by
      rw [eq,show hi p = m from N.ext (act.distinct u mn)])
    exact ⟨_,same ▸ pq⟩

def Secured (s : Setting M) (w : N M) (i σ : M.obj) : Prop :=
  ∀ (x : N M) y, Mark s w i x → IU4102.val σ x.v y → x.v = y

structure MiddleFit (g : Start s) (Y : M.obj) (n₀ w r l : N M) (R a : M.obj)
    (m n : N M) : Prop where
  fit : FitsAt s.P s.L s.W g.D₀ Y n₀ w r m l
  move : IU4102.rel R g.layout.i m.v n.v
  group : IU4102.val g.layout.p₀ n.v a

theorem MiddleFit.swap (req : Demand g Y Z n₀ n₁ w v r l)
    (atI : rank s.P.I r = g.layout.i) (act : Action s R) (old : Holds s R w)
    (chosen : MiddleFit g Y n₀ w r l R a m n) (lb : IU4102.val g.layout.p₀ l.v b)
    (sib : Siblings M.omega s.P.a s.L s.W g.layout.i a b)
    (free : a = b ∨ (¬ Touched s w g.layout.i g.layout.p₀ a ∧
      ¬ Touched s w g.layout.i g.layout.p₀ b)) :
    ∃ σ, ClassSwap M.omega s.P.a s.L s.W g.layout.i g.layout.p₀ n.v l.v a b σ ∧
      Secured s w g.layout.i σ := by
  obtain ⟨σ,sw⟩ := g.layout.left.classes.swapClass s.P.H s.P.hw chosen.group lb sib
  refine ⟨σ,sw,?_⟩
  intro x y used xy
  rcases free with rfl|⟨na,nb⟩
  · apply sw.fixedSingle xy
    · intro eq
      exact chosen.fit.fresh ((marksByAction act req.stage.left.1 old req.ar atI chosen.move).mpr
        ((N.ext eq : x = n) ▸ used))
    · intro eq
      unfold Mark at used
      rw [← atI,rank_index_read req.ar,show x = l from N.ext eq] at used
      exact req.fresh used
  exact sw.fixed _ _ xy (fun xa => na ⟨x,used,xa⟩) (fun xb => nb ⟨x,used,xb⟩)

theorem Layout.middleAction (F : Layout s) (ia : M.mem F.i s.P.a)
    (sh : Shape s w) (sv : Shape s v)
    (rows : MemberRows M.omega s.P.a s.L s.W F.i F.p₀ F.p₁ F.q₀ F.q₁ σ τ)
    (fix : Secured s w F.i σ) (fix' : Secured s v F.i τ) :
    ∃ U T, F.Actions U T ∧ FixTargets s U w ∧ FixTargets s T v ∧
      (∀ x y, IU4102.val σ x y → IU4102.rel U F.i x y) ∧
      (∀ x y, IU4102.val τ x y → IU4102.rel T F.i x y) := by
  obtain ⟨U,T,f,act,low,low',one,two,id'⟩ :=
    rows.joint (c₀:=F.c₀) (c₁:=F.c₁) (e₀:=F.e₀) (e₁:=F.e₁)
      s.P.H s.trees s.zero s.allocation F.ki F.ij F.ka
  exact ⟨_,_,act,F.fixActiveRows sh act.left low one (fun _ _ _ => id' _ _) fix
      (fun _ _ _ => id' _ _),
    F.fixActiveRows sv act.right low' two (fun _ _ _ => id' _ _) fix'
      (fun _ _ _ => id' _ _),
    fun _ _ => (ActiveRows.read act.left ia rows.left.1 one.second _ _).mpr,
    fun _ _ => (ActiveRows.read act.right ia rows.right.1 two.second _ _).mpr⟩

#print axioms marksByAction
#print axioms MiddleFit.swap
#print axioms Layout.middleAction

end IU4102Physical
