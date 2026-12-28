import IU4102UpperDemand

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

def SameSlot (x y : N M) := (side x = 0 ↔ side y = 0) ∧ observed x = observed y

theorem slotCode {x y : Γ → N M} (dx : Num A x) (dy : Num A y) :
    D A (fun t => SameSlot (x t) (y t)) :=
  ((dx.lo.eq (Num.const 0)).iff (dy.lo.eq (Num.const 0))).and (dx.hi.lo.eq dy.hi.lo)

theorem slotEdge (h : SameSlot a b) (m r t : N M) : actualEdge m r t a = actualEdge m r t b := by
  unfold actualEdge
  rw [h.1,h.2]

def FirstSlot (w j : N M) := ∀ l : N M, l < j → ¬ SameSlot (look w l) (look w j)

theorem firstSlotCode (w : N M) : TestCode (FirstSlot w) := by
  intro Γ A j dj
  apply D.allN
  let l := Num.norm (V.last A)
  exact (l.lt dj.up).imp (slotCode ((Num.const w).look l) ((Num.const w).look dj.up)).neg

theorem prune (w : N M) :
    ∃ v, Separated v ∧ (∀ y, Member v y → Member w y) ∧
      ∀ x, Member w x → ∃ y, Member v y ∧ SameSlot x y := by
  let f := positions (FirstSlot w) (lo w)
  let v := tab (lo f) (fun j => look w (look f j))
  have l : lo v = lo f := lo_tab _ _
  have back (j : N M) (hj : j < lo v) :
      look v j = look w (look f j) ∧ look f j < lo w ∧ FirstSlot w (look f j) := by
    have h : j < lo f := l ▸ hj
    exact ⟨look_tab (a:=fun j => look w (look f j)) (graph_exists ((Num.const w).look
      ((Num.const f).look (Num.norm (V.root M))))) h,
      (member_positions (firstSlotCode w) _ _).mp ⟨j,h,rfl⟩⟩
  refine ⟨v,?_,?_,?_⟩
  · intro i j hi hj ne z ob
    have same : SameSlot (look v i) (look v j) := ⟨z,ob⟩
    rw [(back _ hi).1,(back _ hj).1] at same
    have inc := increasing_positions (firstSlotCode w) (lo w)
    rcases IU823FO.total i j with (eq|lt)|lt
    · exact ne eq
    · exact (back _ hj).2.2 _ (inc _ _ lt (l ▸ hj)) same
    exact (back _ hi).2.2 _ (inc _ _ lt (l ▸ hi)) ⟨same.1.symm,same.2.symm⟩
  · rintro _ ⟨j,hj,rfl⟩
    exact ⟨_,(back _ hj).2.1,(back _ hj).1.symm⟩
  rintro x ⟨j,hj,rfl⟩
  let r := Num.norm (V.root M)
  have ex : ∃ i : N M, i < lo w ∧ SameSlot (look w i) (look w j) := ⟨j,hj,Iff.rfl,rfl⟩
  obtain ⟨i,⟨iw,h⟩,least⟩ := TraceP.least_exists
    ((r.lt (Num.const (lo w))).and (slotCode ((Num.const w).look r) (Num.const (look w j)))) ex
  have first : FirstSlot w i := fun k ki e =>
    least k ki ⟨IU823FO.trans ki iw,e.1.trans h.1,e.2.trans h.2⟩
  obtain ⟨a,af,ae⟩ := (member_positions (firstSlotCode w) (lo w) i).mpr ⟨iw,first⟩
  have av : a < lo v := l.symm ▸ af
  exact ⟨_,⟨a,av,((back _ av).1.trans (congrArg (look w) ae))⟩,h.1.symm,h.2.symm⟩

def CoherentBits (w : N M) :=
  ∀ a b, Member w a → Member w b → SameSlot a b → expected a = expected b

theorem mergedLookup (h : Batch M) (act : Actual s h D₀) (ok : CoherentBits w)
    {u : N M} (rs : r ≠ u) (part bound : N M) :
    ∃ m : N M, lo m = part ∧ bound < m ∧
      ∀ z, Member w z → bit h.table (actualEdge m r u z) = expected z := by
  obtain ⟨v,sep,sub,all⟩ := prune w
  have dist := actual_demands_distinct rs sep
  obtain ⟨m,p,b,assign⟩ := act.lookup (demands r u v) part bound dist.1 dist.2
  refine ⟨m,p,b,?_⟩
  intro a ha
  obtain ⟨z,hz,same⟩ := all a ha
  rw [slotEdge same,ok _ _ ha (sub _ hz) same]
  obtain ⟨j,hj,rfl⟩ := hz
  have out := assign j ((show lo (demands r u v) = lo v from lo_tab _ _).symm ▸ hj)
  rw [IU4101LookupBank.address,pattern,desired,demands_read hj,lo_cp,hi_cp,evaluated_template] at out
  exact out

#print axioms mergedLookup
end IU4102Physical
