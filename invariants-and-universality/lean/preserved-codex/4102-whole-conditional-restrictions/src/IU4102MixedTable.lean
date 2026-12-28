import IU4102UpperRows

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
open IU4101RecordKeyFilter IU4101PhysicalLookupJoin IU4101RankLabelledDemands IU4101LookupBank
open IU4101PhysicalPacketRoster IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction
open IU4101NumericBorel IU4101FirstSuccessorRestriction IU4101MixedPhysicalPlacement
variable {s : Setting M} {R T A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ H : M.obj}
variable {n₀ n₁ w₀ w₁ a b l₀ l₁ : N M}
open IU4101DepthSort IU4101SelectedTail IU4101OrderedNumericWords IU4101FiniteRenderBorel
open IU4101DualSuccessorPlacement IU4101LookupSeparation IU4101MarkerOwnership
open IU4101DepthSort IU4101DualSuccessorPlacement
variable (s : Setting M) {label P Q : N M}

def Asks (d i Y : M.obj) (l U label w z : N M) :=
  ∃ a b, Meets w a b ∧ rank s.P.I (lo a) = i ∧ z = ask s d i Y l U label a b

theorem meetsBound (hit : Meets w a b) : hi a ≤ w := by
  obtain ⟨k,_,e⟩ := hit
  exact ll (hi_le_self a) (ll (cpL _ b) (e ▸ look_le_self w k))

theorem askCoherence (cmp : Compatible s H d₀ d₁ k i w v Y Z l₀ l₁)
    (test : ∀ m n : N M, m ≤ w → n ≤ v →
      trial s d₀ i m P = trial s d₁ i n Q → Restricted s H d₀ d₁ k i m n)
    (a₀ : Asks s d₀ i Y l₀ P label w a) (a₁ : Asks s d₁ i Z l₁ Q label v b)
    (same : SameSlot a b) : expected a = expected b := by
  obtain ⟨x,y,xy,r₀,rfl⟩ := a₀
  obtain ⟨t,u,tu,r₁,rfl⟩ := a₁
  have eq := congrArg hi same.2
  simp only [observed,ask,hi_cp,lo_cp] at eq
  have iff := cmp _ _ _ _ xy tu r₀ r₁ (test _ _ (meetsBound xy) (meetsBound tu) eq)
  rw [askBit,askBit,requestBit,requestBit,iff]

theorem askNotLow (a₀ : Asks s d₀ i Y l₀ P label w a) :
    IU4101RankLabelledDemands.side a ≠ 0 := by
  obtain ⟨_,_,_,_,rfl⟩ := a₀
  simp only [IU4101RankLabelledDemands.side,ask,lo_cp]
  exact nz

theorem outputAsk (h : Batch M) (r : N M)
    (out : ∀ z, Asks s d₀ i Y l₀ P label w z →
      bit h.table (actualEdge m r (rankIndex s.P i) z) = expected z) :
    UpperOutput s h d₀ i w Y l₀ P label m := by
  intro a b hit rk
  have e := out _ ⟨a,b,hit,rk,rfl⟩
  rw [actualAsk,askBit] at e
  rw [e,requestBit_eq]

theorem mixedTable (h : Batch M) (act : Actual s h D₀)
    (hd : M.mem d₀ s.P.X) (ht : M.mem d₁ s.P.X)
    (ki : IU4102.succ k i) (ia : M.mem i s.P.a)
    (sub : M.sub H (alphabet (bookOf s h) d₀ k))
    (sub' : M.sub H (alphabet (bookOf s h) d₁ k))
    (dem : UpperDemand s d₀ d₁ k i H w v Y Z l₀ l₁) :
    MixedTable s h d₀ d₁ k i H w v Y Z l₀ l₁ := by
  obtain ⟨W,on,tests⟩ := compactTests s h hd ht ki ia sub sub' (cp w v)
  refine ⟨W,on,?_⟩
  intro U V uv hit label part bound r low rs sep zl
  obtain ⟨L,Lspec⟩ := upperRows s d₀ i Y l₀ U label w
  obtain ⟨T,Tspec⟩ := upperRows s d₁ i Z l₁ V label v
  let all := append low (append L T)
  have mem (z) : Member all z ↔ Member low z ∨
      Asks s d₀ i Y l₀ U label w z ∨ Asks s d₁ i Z l₁ V label v z := by
    unfold all
    rw [append_members,append_members,Lspec,Tspec]
    rfl
  have zou : ∀ z, Member low z → IU4101RankLabelledDemands.side z = 0 := by
    rintro _ ⟨j,hj,rfl⟩
    exact zl _ hj
  have cut := tests U V uv hit
  have ok : CoherentBits all := by
    intro a b ha hb eq
    rcases (mem _).mp ha with x|x|x <;> rcases (mem _).mp hb with y|y|y
    · obtain ⟨j,hj,rfl⟩ := x
      obtain ⟨u,hu,rfl⟩ := y
      have e : j = u := byContradiction (fun ne => sep _ _ hj hu ne eq.1 eq.2)
      rw [e]
    · exact (askNotLow s y (eq.1.mp (zou _ x))).elim
    · exact (askNotLow s y (eq.1.mp (zou _ x))).elim
    · exact (askNotLow s x (eq.1.mpr (zou _ y))).elim
    · exact askCoherence s dem.left (fun _ _ a b =>
        (cut _ _ (ll a (cpL _ _)) (ll b (cpL _ _))).1) x y eq
    · exact askCoherence s dem.cross (fun _ _ a b =>
        (cut _ _ (ll a (cpL _ _)) (ll b (cpR _ _))).2.2) x y eq
    · exact (askNotLow s x (eq.1.mpr (zou _ y))).elim
    · exact (askCoherence s dem.cross (fun _ _ a b =>
        (cut _ _ (ll a (cpL _ _)) (ll b (cpR _ _))).2.2) y x ⟨eq.1.symm,eq.2.symm⟩).symm
    exact askCoherence s dem.right (fun _ _ a b =>
      (cut _ _ (ll a (cpR _ _)) (ll b (cpR _ _))).2.1) x y eq
  obtain ⟨m,p,b,out⟩ := mergedLookup h act ok (rs.resolve_right fun n => n ia) part bound
  exact ⟨m,p,b,fun j hj => out _ ((mem _).mpr (.inl ⟨j,hj,rfl⟩)),
    outputAsk s h r (fun _ hz => out _ ((mem _).mpr (.inr (.inl hz)))),
    outputAsk s h r (fun _ hz => out _ ((mem _).mpr (.inr (.inr hz))))⟩

theorem mixedTableAbsent (h : Batch M) (act : Actual s h D₀)
    (ia : ¬ M.mem i s.P.a) (sh : Shape s w) (sv : Shape s v) :
    MixedTable s h d₀ d₁ k i H w v Y Z l₀ l₁ := by
  refine ⟨_,empty_over s H d₀ k,?_⟩
  intro U V _ _ label part bound r low _ sep zl
  have ok : CoherentBits low := by
    rintro _ _ ⟨j,hj,rfl⟩ ⟨u,hu,rfl⟩ eq
    have e : j = u := byContradiction (fun ne => sep _ _ hj hu ne eq.1 eq.2)
    rw [e]
  obtain ⟨m,p,b,out⟩ := mergedLookup h act ok (ne_of_lt (next r)) part bound
  refine ⟨m,p,b,?_,?_,?_⟩
  · intro j hj
    have e := out _ ⟨j,hj,rfl⟩
    simp only [actualEdge,zl j hj,ite_true] at e ⊢
    exact e
  · intro a b hit rk
    exact (ia (rk ▸ active_mem (sh.2.2 a b hit))).elim
  intro a b hit rk
  exact (ia (rk ▸ active_mem (sv.2.2 a b hit))).elim

end IU4102Physical
