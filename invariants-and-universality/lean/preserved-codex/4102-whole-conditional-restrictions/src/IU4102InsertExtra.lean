import IU4102InsertExtraNew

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

theorem existingExtra (h : Batch M) (act : Actual s h D₀) (key : HiddenLookup h.table)
    (real' : g.Physical h d₀ d₁) (req : Demand g Y Z n₀ n₁ w v r l)
    (atJ : rank s.P.I r = g.layout.j)
    (mk : Mark s w g.layout.j t) (lt : InGroup g.layout.e₀ l.v t.v) :
    Placed g Y Z n₀ n₁ w v r l := by
  let F := g.layout
  have ja : M.mem F.j s.P.a := atJ ▸ active_mem req.ar
  have ia := s.trees.height.1 _ ja _ (IU4103.succMem F.ij)
  obtain ⟨R,T,pair,old,old'⟩ := req.stage.done
  obtain ⟨A,B,data⟩ := g.realized h real' pair
  have sh := req.stage.left.1
  have many : ¬ Private (bookOf s h) d₀ d₁ F.k ∧ LocalOnly s h d₀ d₁ F.k F.i := by
    apply Classical.byContradiction
    intro no
    obtain ⟨u,lu,tu⟩ := lt
    have eq : l = t := N.ext (data.left.extra.unique no _ _ _ lu tu)
    unfold Mark at mk
    rw [←atJ,rank_index_read req.ar,←eq] at mk
    exact req.fresh mk
  have pri := data.split.prior
  have sub := extra_sub s h d₀ d₁ F.k F.i
  have priv := hidden_extra s h act pri ia F.ki many.1 many.2
  obtain ⟨a,_,at'⟩ := markedSource sh old ja mk
  obtain ⟨m,_,eq,fresh,dn,up⟩ := hidden_fits s h act key pri.left sh ja F.ij sub priv Y a l
  obtain ⟨x,mx⟩ := pair.1.defined ja m.ok
  let n : N M := ⟨x,(pair.1.types mx).2.2⟩
  have mn : IU4102.rel R F.j m.v n.v := mx
  have nt : InGroup F.e₀ n.v t.v :=
    (data.extraLeft many.1 m a n.v t.v mn at').mpr (restricted_symm s eq)
  have nl : InGroup F.e₀ n.v l.v := by
    obtain ⟨u,nu,tu⟩ := nt
    obtain ⟨y,ly,ty⟩ := lt
    exact ⟨_,nu,(IU4103.unique data.left.extra.labels ty tu) ▸ ly⟩
  have fit : FitsAt s.P s.L s.W g.D₀ Y n₀ w r m l := by
    have rj : rankIndex s.P F.j = r := by rw [←atJ,rank_index_read req.ar]
    rw [rj] at fresh
    have stage := req.stage.left
    rw [real'.1] at stage ⊢
    refine ⟨fresh,?_,?_,?_,?_⟩
    · intro p q hit pr
      rw [atJ] at pr ⊢
      by_cases ok : Over s (extraAlphabet s h d₀ d₁ F.k F.i) d₀ F.i
          (hi (term (bookOf s h) d₀ F.i (hi p)))
      · have same := IU4101.succUniq s.P.H pr F.ij
        have kl := splitHold sh old hit same
        have mem := (data.classes.common_iff s h data.split kl).mpr
          ((extra_iff s h act pri ia F.ki many.1).mp ok)
        have bit := markedLink stage data.split.left old ja F.ij mk (middleMark sh hit same)
        have left := data.typed.2.2.2.2.2.1 _ _ _ nt mem
        have right := req.typed.2.2.2.2.2.1 _ _ _ lt mem
        exact (middleMoveBit data.split.left F.ij mn kl).trans
          (left.trans (bit.trans (right.symm.trans (middleLink F.ij).symm)))
      exact dn _ _ hit pr ok
    · rw [atJ]
      exact up
    · rw [atJ]
      exact fun zero => (zero _ (IU4103.succMem F.ij)).elim
    rw [atJ]
    exact fun li => (li.2 ⟨_,F.ij⟩).elim
  exact placeExtra req atJ pair old old' fit mn (nl.sameParent data.left.extra) (.inl nl)

/-- An extra-row demand, including continuing upper rows. In an occupied class
the shared links are already locked. In a new class we first realize the
visible links, then change only a hidden key if the alphabet omits a letter. -/
theorem insertExtra (h : Batch M) (g : Start s) (_ad : IU4102.AD M.omega)
    (act : Actual s h D₀) (key : HiddenLookup h.table) (real' : g.Physical h d₀ d₁)
    (req : Demand g Y Z n₀ n₁ w v r l) (atJ : rank s.P.I r = g.layout.j) :
    Placed g Y Z n₀ n₁ w v r l := by
  by_cases hit : ∃ t, Mark s w g.layout.j t ∧ InGroup g.layout.e₀ l.v t.v
  · obtain ⟨_,mk,lt⟩ := hit
    exact existingExtra h act key real' req atJ mk lt
  exact freshExtra h act key real' req atJ (fun _ mk lt => hit ⟨_,mk,lt⟩)

#print axioms existingExtra
#print axioms insertExtra
end IU4102Physical
