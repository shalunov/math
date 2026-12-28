import IU4102HiddenKeySigns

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

theorem hidden_fits (s : Setting M) (h : Batch M) (act : Actual s h D₀)
    (key : HiddenLookup h.table) (hd : M.mem d₀ s.P.X) (sh : Shape s w)
    (ia : M.mem i s.P.a) (ki : IU4102.succ k i)
    (sub : M.sub H (alphabet (bookOf s h) d₀ k))
    (priv : ∃ x, M.mem x (alphabet (bookOf s h) d₀ k) ∧ ¬ M.mem x H)
    (Y : M.obj) (m l : N M) :
    ∃ n : N M, Siblings M.omega s.P.a s.L s.W i m.v n.v ∧
      Restricted s H d₀ d₀ k i m n ∧ ¬ SourceUsed w (cp (rankIndex s.P i) n) ∧
      (∀ a b, Meets w a b → IU4102.succ (rank s.P.I (lo a)) i →
        ¬ Over s H d₀ k (hi (term (bookOf s h) d₀ k (hi a))) →
        (RawTest (prepared (bookOf s h) d₀) i n.v (hi a).v (0 : N M).v ↔
         RawTest Y i l.v (hi b).v (0 : N M).v)) ∧
      ∀ a b, Meets w a b → IU4102.succ i (rank s.P.I (lo a)) →
        (RawTest (prepared (bookOf s h) d₀) (rank s.P.I (lo a)) (hi a).v n.v (0 : N M).v ↔
         RawTest Y (rank s.P.I (lo a)) (hi b).v l.v (0 : N M).v) := by
  obtain ⟨j,ij⟩ := IU4103.adjunction s.P.H i i
  have dp : TestCode (fun m => ¬ Over s H d₀ k (hi (term (bookOf s h) d₀ k m))) :=
    fun t => (lower_code s h d₀ H k t).neg
  obtain ⟨L,B,ls⟩ := source_signs sh k (P:=fun m => ¬ Over s H d₀ k (hi (term (bookOf s h) d₀ k m))) (test:=downTest Y i l) dp (IU4101Lock.down_code Y i l)
  obtain ⟨U,C,us⟩ := source_signs sh j (P:=fun _ => True) (test:=upTest Y j l) all_code (IU4101Lock.up_code Y j l)
  obtain ⟨n,big,sib,eq,dn,up⟩ := hidden_member s h act key hd ia ki ij (high:=U)
    (fun ⟨t,ht⟩ => (us.includeAt t ht).1) sub priv m L B C w
    (fun t ht => (ls.includeAt t ht).2) ls.distinct us.distinct
  refine ⟨n,sib,eq,source_avoids big _,?_,?_⟩
  · intro a b hit pr off
    obtain ⟨t,ht,e,ok⟩ := ls.hit _ _ hit (IU4101.succUniq s.P.H pr ki) off
    have read := dn t ht
    rw [e] at read
    rw [raw_answer s h act ia ki,read]
    exact ok
  intro a b hit pr
  have same := same_successor pr ij
  obtain ⟨t,ht,e,ok⟩ := us.hit _ _ hit same trivial
  have read := up t ht
  rw [e] at read
  rw [same,raw_answer s h act (us.includeAt t ht).1 ij,read]
  exact ok


theorem arbitrary_fits (s : Setting M) (h : Batch M) (act : Actual s h D₀)
    (hd : M.mem d₀ s.P.X) (sh : Shape s w)
    (ia : M.mem i s.P.a) (ki : IU4102.succ k i)
    (H : M.obj)
    (Y : M.obj) (m l : N M) :
    ∃ n : N M, Siblings M.omega s.P.a s.L s.W i m.v n.v ∧
      FreshClass s H d₀ k i w n ∧ ¬ SourceUsed w (cp (rankIndex s.P i) n) ∧
      (∀ a b, Meets w a b → IU4102.succ (rank s.P.I (lo a)) i →
        Over s H d₀ k (hi (term (bookOf s h) d₀ k (hi a))) →
        (RawTest (prepared (bookOf s h) d₀) i n.v (hi a).v (0 : N M).v ↔
         RawTest Y i l.v (hi b).v (0 : N M).v)) ∧
      ∀ a b, Meets w a b → IU4102.succ i (rank s.P.I (lo a)) →
        (RawTest (prepared (bookOf s h) d₀) (rank s.P.I (lo a)) (hi a).v n.v (0 : N M).v ↔
         RawTest Y (rank s.P.I (lo a)) (hi b).v l.v (0 : N M).v) := by
  obtain ⟨j,ij⟩ := IU4103.adjunction s.P.H i i
  have dp : TestCode (fun m => Over s H d₀ k (hi (term (bookOf s h) d₀ k m))) :=
    lower_code s h d₀ H k
  obtain ⟨L,B,ls⟩ := source_signs sh k (P:=fun m => Over s H d₀ k (hi (term (bookOf s h) d₀ k m))) (test:=downTest Y i l) dp (IU4101Lock.down_code Y i l)
  obtain ⟨U,C,us⟩ := source_signs sh j (P:=fun _ => True) (test:=upTest Y j l) all_code (IU4101Lock.up_code Y j l)
  have target := ClassTargets.whole s h act hd ij (k:=k) (H:=H) (low:=L) (up:=U)
    (fun t ht => (ls.includeAt t ht).2) ls.distinct (fun t ht => (us.includeAt t ht).1) us.distinct
  obtain ⟨n,sib,_,eq,dn,up⟩ := arbitrary_class s h act hd ia ki ij target m B C 0 w
  have big := eq.above
  refine ⟨n,sib,eq,source_avoids big _,?_,?_⟩
  · intro a b hit pr off
    obtain ⟨t,ht,e,ok⟩ := ls.hit _ _ hit (IU4101.succUniq s.P.H pr ki) off
    have read := dn t ht
    rw [e] at read
    rw [raw_answer s h act ia ki,read]
    exact ok
  intro a b hit pr
  have same := same_successor pr ij
  obtain ⟨t,ht,e,ok⟩ := us.hit _ _ hit same trivial
  have read := up t ht
  rw [e] at read
  rw [same,raw_answer s h act (us.includeAt t ht).1 ij,read]
  exact ok

#print axioms hidden_fits
#print axioms arbitrary_fits
end IU4102Physical
