import IU4102NewClassShared
import IU4102CoordinateProjection
import IU4102ComposeActions

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 86000000
set_option maxRecDepth 22000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i j c c' p p' q q' : M.obj} {m n l r U V' : N M}

open IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
variable {a b u z : N M}

open IU4101PhysicalCandidate IU4101OrdinalWords IU4101LimitActualPath IU4101TwoSortStage

open IU4101RankLabelledDemands IU4101PhysicalInteger IU4101PhysicalWordSemantics
open IU4101RecordPayloadIdentity IU4101CanonicalDemandTransfer IU4101UpperSemanticPlacement
open IU4101CanonicalRawPoint IU4101OrderedNumericWords IU4101PhysicalMainWindow
open IU4101MixedPhysicalPlacement IU4101ActualMixedChild IU4101LookupBank IU4101MarkerOwnership
variable {K : M.obj} {low up downBits upBits part bound W : N M}
variable {R T Y Z f f' y : M.obj} {low' up' guard : N M}

structure SourceList (R i : M.obj) (moved src : N M) : Prop where
  len : lo src = lo moved
  slot : ∀ x, x < lo moved → IU4102.rel R i (look src x).v (look moved x).v

theorem pull_list (per : TreeAction M.omega s.P.a s.L s.W R)
    (moved : N M) (present : ∀ x, x < lo moved → M.mem i s.P.a) :
    ∃ src, SourceList R i moved src := by
  by_cases ia : M.mem i s.P.a
  · obtain ⟨A,inv,eq⟩ := per.inverse s.P.H
    obtain ⟨f,row⟩ := IU4103.total inv.family ia
    have pf := (IU4103.typed inv.family row).2
    let pull := fun x => asN M (read M f (look moved x).v)
    have code : Inside pull := graph_exists
      (Num.norm ((V.const f).rd ((Num.const moved).look (Num.norm (V.root M))).v))
    refine ⟨tab (lo moved) pull,lo_tab _ _,?_⟩
    intro x hx
    obtain ⟨u,ru⟩ := IU4103.total pf.1 (look moved x).ok
    let v : N M := ⟨u,(IU4103.typed pf.1 ru).2⟩
    have pu : pull x = v := by
      unfold pull
      rw [read_old pf.1 ru]
      exact asN_v v
    rw [look_tab code hx,pu]
    exact (eq _ _ _).mp ⟨f,row,ru⟩
  exact ⟨moved,rfl,fun x hx => (ia (present x hx)).elim⟩

theorem SourceList.distinct (per : TreeAction M.omega s.P.a s.L s.W R)
    (src : SourceList R i low low')
    (ne : ∀ x y, x < lo low → y < lo low → x ≠ y → look low x ≠ look low y) :
    ∀ x y, x < lo low' → y < lo low' → x ≠ y → look low' x ≠ look low' y := by
  rw [src.len]
  intro x y hx hy neq same
  exact ne x y hx hy neq (N.ext (per.single (src.slot _ hx) (same.symm ▸ src.slot _ hy)))

def Shields (R i : M.obj) (bound guard : N M) :=
  ∀ m n : N M, IU4102.rel R i m.v n.v → n ≤ bound → m ≤ guard

theorem shield (per : TreeAction M.omega s.P.a s.L s.W R) (ia : M.mem i s.P.a)
    (bound : N M) : ∃ g, Shields R i bound g := by
  obtain ⟨f,row⟩ := IU4103.total per.family ia
  have perm := (IU4103.typed per.family row).2
  obtain ⟨b,bw,bd⟩ := reverseBound s.P.H s.P.hw perm.1 perm.2.1 (S bound).ok
  let g : N M := ⟨b,bw⟩
  exact ⟨g,fun m n mn nb => le_of_lt (show m < g from bd _ _ ((per.readAt row).mp mn) (ltS.mpr nb))⟩

def Untouched (p : M.obj) (bound n : N M) := ∀ l : N M, l ≤ bound → ¬ InGroup p n.v l.v

theorem FreshClass.untouched (per : TreeAction M.omega s.P.a s.L s.W R)
    (exact' : ∀ (m n : N M) (b y : M.obj), IU4102.rel R i m.v b → IU4102.rel R i n.v y →
      (InGroup p b y ↔ Restricted s H d d k i m n))
    (protect : Shields R i bound guard) (mn : IU4102.rel R i m.v n.v)
    (fresh : FreshClass s H d k i guard m) : Untouched p bound n := by
  intro l lb group
  obtain ⟨x,xl⟩ := per.ontoAt (per.types mn).1 l.ok
  let z : N M := ⟨x,(per.types xl).2.1⟩
  exact fresh.other z (protect z l xl lb) ((exact' m z _ _ mn xl).mp group)

def MovedBits (Y i j : M.obj) (low up downBits upBits n : N M) :=
  (∀ x, x < lo low → (LinkBit Y i n.v (look low x).v ↔ IU823FO.bool (look downBits x) = 1)) ∧
  ∀ x, x < lo up → (LinkBit Y j (look up x).v n.v ↔ IU823FO.bool (look upBits x) = 1)

theorem ClassBitsAt.moved (act : Actual s h D₀)
    (per : DiagramMove M.omega s.P.a s.L s.W R (prepared (bookOf s h) d) Y)
    (ki : IU4102.succ k i) (ij : IU4102.succ i j)
    (dn : SourceList R k low low') (hi' : SourceList R j up up')
    (mn : IU4102.rel R i m.v n.v)
    (bits : ClassBitsAt s h d k i j low' up' downBits upBits m) :
    MovedBits Y i j low up downBits upBits n := by
  constructor
  · intro x hx
    rw [← per.link s.P.H ki mn (dn.slot x hx),link_answer s h act (per.per.types mn).1 ki,
      bits.1 x (dn.len.symm ▸ hx)]
  intro x hx
  rw [← per.link s.P.H ij (hi'.slot x hx) mn,
    link_answer s h act (per.per.types (hi'.slot x hx)).1 ij,bits.2 x (hi'.len.symm ▸ hx)]

#print axioms pull_list
#print axioms SourceList.distinct
#print axioms shield
#print axioms FreshClass.untouched
#print axioms ClassBitsAt.moved

end IU4102PreparedSplit
