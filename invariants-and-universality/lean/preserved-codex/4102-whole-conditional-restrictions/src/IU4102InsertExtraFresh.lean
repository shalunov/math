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

theorem newRestrictedFit (s : Setting M) (h : Batch M) (act : Actual s h D₀)
    (key : HiddenLookup h.table) (hd : M.mem d₀ s.P.X) (sh : Shape s w)
    (ar : active s.P r) (atI : rank s.P.I r = i) (ki : IU4102.succ k i)
    (sub : M.sub H (alphabet (bookOf s h) d₀ k))
    (Y : M.obj) (n₀ m l : N M) :
    ∃ n : N M, Siblings M.omega s.P.a s.L s.W i m.v n.v ∧
      (∀ t, t ≤ w → ¬ Restricted s H d₀ d₀ k i n t) ∧
      FitsAt s.P s.L s.W (prepared (bookOf s h) d₀) Y n₀ w r n l := by
  subst i
  have ia := active_mem ar
  obtain ⟨b,sib,fresh,unused,dn,up⟩ := arbitrary_fits s h act hd sh ia ki H Y m l
  rw [rank_index_read ar] at unused
  by_cases priv : ∃ x, M.mem x (alphabet (bookOf s h) d₀ k) ∧ ¬ M.mem x H
  · obtain ⟨n,sib',eq,un,dn',up'⟩ := hidden_fits s h act key hd sh ia ki sub priv Y b l
    rw [rank_index_read ar] at un
    refine ⟨n,sib.trans sib',fun t ht hit => fresh.other t ht (restricted_trans s h sub eq hit),
      un,?_,up',fun z => (z _ (IU4103.succMem ki)).elim,fun li => (li.2 ⟨k,ki⟩).elim⟩
    intro p q hit pr
    by_cases ok : Over s H d₀ k (hi (term (bookOf s h) d₀ k (hi p)))
    · have same : SameView (bookOf s h) d₀ d₀ k (hi p) (hi p) := ⟨rfl,rfl,fun _ _ => rfl⟩
      have first := dn _ _ hit pr ok
      rw [raw_answer s h act ia ki,restricted_answer s h eq ok same] at first
      rw [raw_answer s h act ia ki]
      exact first
    exact dn' _ _ hit pr ok
  refine ⟨b,sib,fresh.other,unused,?_,up,fun z => (z _ (IU4103.succMem ki)).elim,
    fun li => (li.2 ⟨k,ki⟩).elim⟩
  intro p q hit pr
  apply dn _ _ hit pr
  exact fun t ht => Classical.byContradiction (fun no =>
    priv ⟨_,over_alphabet s h _ _ _ t ht,no⟩)

#print axioms newRestrictedFit
end IU4102Physical
