import IU4102SplitCompatible
import IU4102NewClassLookup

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
open IU4101OrderedNumericWords IU4101PhysicalPacketRoster IU4101RankLabelledDemands IU4101LookupBank
open IU4101PhysicalLookupJoin IU4101MarkerSpine IU4101RecordKeyFilter
variable {H : M.obj} {template δ label part cap val' V' : N M}
variable (s : Setting M) (h : Batch M)


def UpFit (s : Setting M) (D Y : M.obj) (w r m l : N M) :=
  ∀ p q : N M, Meets w p q → IU4102.succ (rank s.P.I r) (rank s.P.I (lo p)) →
    (RawTest D (rank s.P.I (lo p)) (hi p).v m.v (0 : N M).v ↔
      RawTest Y (rank s.P.I (lo p)) (hi q).v l.v (0 : N M).v)

def DownFit (s : Setting M) (D Y : M.obj) (w r m l : N M) :=
  ∀ p q : N M, Meets w p q → IU4102.succ (rank s.P.I (lo p)) (rank s.P.I r) →
    (RawTest D (rank s.P.I r) m.v (hi p).v (0 : N M).v ↔
      RawTest Y (rank s.P.I r) l.v (hi q).v (0 : N M).v)

def SplitFit (s : Setting M) (h : Batch M) (d₀ d₁ Y Z : M.obj) (n w v r b l l' δ : N M) :=
  ∃ m m' : N M, Siblings M.omega s.P.a s.L s.W (rank s.P.I r) b.v m.v ∧
    SameView (bookOf s h) d₀ d₁ (rank s.P.I r) m m' ∧
    (∀ x, Occurs s d₀ r δ x → Occurs s d₀ r (hi (term (bookOf s h) d₀ (rank s.P.I r) m)) x) ∧
    FitsAt s.P s.L s.W (prepared (bookOf s h) d₀) Y n w r m l ∧
    UpFit s (prepared (bookOf s h) d₁) Z v r m' l'

theorem upFitOfVisible (act : Actual s h D₀) (hd : M.mem d₀ s.P.X)
    (ki : IU4102.succ (rank s.P.I r) i) (sh : Shape s w)
    (lab : lo (term (bookOf s h) d₀ (rank s.P.I r) m) = cp val' label)
    (sem : Cross s.P s.B s.C s.E d₀ d₀ (rankIndex s.P (rank s.P.I r))
      (hi (term (bookOf s h) d₀ (rank s.P.I r) m)) template)
    (run : UpperOutput s h d₀ i w Y l template label val') :
    UpFit s (prepared (bookOf s h) d₀) Y w r m l := by
  intro p q pq suc
  have eq := IU4103.succEq s.P.H suc ki
  have ia := eq ▸ active_mem (sh.2.2 _ _ pq)
  have tr := trial_alias s hd ia ki sem (hi p)
  rw [eq,succ_mask (P:=s.P) ia ki (prepared_mem _ (native_data s h act).2 d₀) (hi p) m,
    answer_read s h act ia ki,answer]
  unfold trial full at tr
  rw [lab,tr]
  exact run p q pq eq

theorem splitFinish (act : Actual s h D₀)
    (e : Earlier s h d₀ d₁ (rank s.P.I r)) (ki : IU4102.succ (rank s.P.I r) i)
    (sh : Shape s w) (sv : Shape s v) (ar : active s.P r)
    (sib : Siblings M.omega s.P.a s.L s.W (rank s.P.I r) b₀.v m.v)
    (ready : Vertex s.P s.L s.W (prepared (bookOf s h) d₀) Y n w r m l)
    (dn : DownFit s (prepared (bookOf s h) d₀) Y w r m l)
    (lab : lo (term (bookOf s h) d₀ (rank s.P.I r) m) = cp val' label)
    (sem : Cross s.P s.B s.C s.E d₀ d₀ r (hi (term (bookOf s h) d₀ (rank s.P.I r) m)) template)
    (cross : Cross s.P s.B s.C s.E d₀ d₁ r template V')
    (keep : ∀ x, Occurs s d₀ r δ x → Occurs s d₀ r template x)
    (run : UpperOutput s h d₀ i w Y l template label val')
    (run' : UpperOutput s h d₁ i v Z l' V' label val') :
    SplitFit s h d₀ d₁ Y Z n w v r b₀ l l' δ := by
  have sem' : Cross s.P s.B s.C s.E d₀ d₀ (rankIndex s.P (rank s.P.I r))
      (hi (term (bookOf s h) d₀ (rank s.P.I r) m)) template := by rw [rank_index_read ar]; exact sem
  have c : Cross s.P s.B s.C s.E d₀ d₁ (rankIndex s.P (rank s.P.I r)) template V' := by
    rw [rank_index_read ar]; exact cross
  obtain ⟨m',same⟩ := (matched_iff s h e.right e.here e.below m act).mpr
    (over_cross s h (cross_chain sem' c))
  have rev : Cross s.P s.B s.C s.E d₀ d₁ (rankIndex s.P (rank s.P.I r))
      (hi (term (bookOf s h) d₀ (rank s.P.I r) m))
      (hi (term (bookOf s h) d₁ (rank s.P.I r) m')) := same.2
  exact ⟨m,m',sib,same,fun _ o => occurs_semantic s sem (keep _ o),
    ⟨ready.1,dn,upFitOfVisible s h act e.left ki sh lab sem' run,ready.2.1,ready.2.2⟩,
    upFitOfVisible s h act e.right ki sv (same.1.symm.trans lab)
      (cross_chain (IU4101Lock.cross_reverse rev) (cross_chain sem' c)) run'⟩

#print axioms upFitOfVisible
#print axioms splitFinish
end IU4102Physical
