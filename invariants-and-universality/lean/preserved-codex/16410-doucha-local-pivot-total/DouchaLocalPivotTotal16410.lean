import DouchaInactiveRawPivot16410

/-! Exhaustive local step on the concrete boxed Good stage, with both
branches returning the same validated interface. This is not a coded
recursive history or a claim about a mixed-word norm. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 115000000
set_option maxRecDepth 27000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def RawCertifiedPivotEdge (M : ZFCModel.{0})
    (seed l id omega z one N depth paths lo hi n caps stage before after : M.obj) : Prop :=
  (∃ k pivot, RawSelectedPivotStep M seed l id omega z one N depth paths lo hi n caps stage k pivot before after) ∨
  RawInactivePivotStep M seed id omega z one N depth paths lo hi n caps stage before after

theorem dRawCertifiedPivotEdge (M : ZFCModel.{0})
    (seed l id omega z one N depth paths lo hi n caps stage before after : Nat) :
    M.D (fun s => RawCertifiedPivotEdge M (s seed) (s l) (s id) (s omega) (s z) (s one)
      (s N) (s depth) (s paths) (s lo) (s hi) (s n) (s caps) (s stage) (s before) (s after)) := by
  unfold RawCertifiedPivotEdge
  exact (D.some (D.some (dRawSelectedPivotStep M (seed+2) (l+2) (id+2) (omega+2) (z+2) (one+2)
    (N+2) (depth+2) (paths+2) (lo+2) (hi+2) (n+2) (caps+2) (stage+2) 1 0 (before+2) (after+2)))).either
    (dRawInactivePivotStep M seed id omega z one N depth paths lo hi n caps stage before after)

theorem raw_certified_pivot_edge_graph (M : ZFCModel.{0})
    (Box seed l id N depth paths lo hi n caps stage : M.obj) :
    ∃ E, M.Rel Box Box E (fun before after => RawCertifiedPivotEdge M seed l id M.omega M.empty M.one
      N depth paths lo hi n caps stage before after) := by
  let env := push seed (push l (push id (push M.omega (push M.empty (push M.one (push N (push depth (push paths (push lo (push hi (push n (push caps (M.env stage)))))))))))))
  exact M.relate Box Box env (fun s => RawCertifiedPivotEdge M (s 2) (s 3) (s 4) (s 5) (s 6)
    (s 7) (s 8) (s 9) (s 10) (s 11) (s 12) (s 13) (s 14) (s 15) (s 0) (s 1))
    (dRawCertifiedPivotEdge M 5 6 7 8 9 10 11 12 13 14 15 16 17 18 0 1)

theorem RawCertifiedPivotEdge.nextCap
    {seed l id omega z one N depth paths lo hi n caps stage before r q costs totals : M.obj}
    (H : RawCertifiedPivotEdge M seed l id omega z one N depth paths lo hi n caps stage before
      (PackPivot M r q costs totals)) :
    RawAtPivotCap M caps (M.succ stage) omega z one n totals := by
  rcases H with ⟨k,pivot,sel⟩|inactive
  · obtain ⟨_,_,_,_,r',q',c',t',next,_,pack,ss,_,_,_,_,_,_,_,_,cap⟩ := sel
    obtain ⟨_,_,_,eq⟩ := pack_pivot_inj (raw_pack_pivot_iff.mp pack)
    rwa [ss,← eq] at cap
  · obtain ⟨r',q',c',t',next,pack,eq,_,ss,_,_,_,cap⟩ := inactive
    obtain ⟨_,_,_,same⟩ := pack_pivot_inj (eq.symm.trans (raw_pack_pivot_iff.mp pack))
    rwa [ss,← same] at cap

structure LocalCertifiedPivotOutput (M : ZFCModel.{0})
    (seed l id n N depth paths lo hi caps stage Box Good r q costs totals pat ps charge newTotals marks : M.obj) : Prop where
  inBox : M.mem (PackPivot M pat ps charge newTotals) Box
  good : M.atPair Good (M.succ stage) (PackPivot M pat ps charge newTotals)
  edge : RawCertifiedPivotEdge M seed l id M.omega M.empty M.one N depth paths lo hi n caps stage
    (PackPivot M r q costs totals) (PackPivot M pat ps charge newTotals)
  processed : ProcessedPivotMarks M seed l pat id M.empty n N depth paths lo hi (M.succ stage) marks
  atStage : ∃ k, M.mem k (M.succ n) ∧ M.atPair marks stage k
  cap : RawAtPivotCap M caps (M.succ stage) M.omega M.empty M.one n newTotals
  prior : ∀ v, M.mem v stage → ∀ j, NodeResidue M N depth paths lo hi v j →
    M.app pat j = M.app r j ∧ M.app charge j = M.app costs j
  future : ∀ v, M.mem v N → ¬M.mem v (M.succ stage) → ∀ j,
    NodeResidue M N depth paths lo hi v j → M.app pat j = M.app seed j

/-- The actual current finite residue either has a nonunit row with a
literal selected rank, or it is inactive and gets the sentinel mark.
Both cases advance the same original state interface. -/
theorem local_certified_pivot_total {B L R U : GroupCode M}
    {f g h d e Q n N space parent depth paths lo hi val x y l p Box Good seed caps r q costs totals stage marks : M.obj}
    {initial ceiling : Radius M}
    (IB : LiteralInclusion B U f) (IL : LiteralInclusion L U g) (IR : LiteralInclusion R U h)
    (DL : MetricCuts L d) (DR : MetricCuts R e) (Qprod : M.Product M.omega M.omega Q)
    (hn : M.mem n M.omega) (sN : M.mem stage N)
    (H : PivotGoodGraph M B L R U d e n Q N space parent depth paths lo hi val x y l p Box Good)
    (before : M.atPair Good stage (PackPivot M r q costs totals))
    (seedMap : M.Map seed n U.carrier)
    (futureSeed : ∀ v, M.mem v N → ¬M.mem v stage → ∀ j,
      NodeResidue M N depth paths lo hi v j → M.app r j = M.app seed j)
    (processed : ProcessedPivotMarks M seed l r U.id M.empty n N depth paths lo hi stage marks)
    (reserve : ProgressiveReserve M Q N caps initial ceiling)
    (oldCap : RawAtPivotCap M caps stage M.omega M.empty M.one n totals)
    (overlap : ∀ a, M.mem a L.carrier → M.mem a R.carrier → M.mem a B.carrier) :
    ∃ pat ps charge newTotals marks',
      LocalCertifiedPivotOutput M seed l U.id n N depth paths lo hi caps stage Box Good
        r q costs totals pat ps charge newTotals marks' := by
  obtain ⟨M0,future⟩ := (H.publish_readback hn IB.sub ((M.mem_succ _ _).mpr (.inl sN))).mp before
  classical
  by_cases active : ∃ j, NodeResidue M N depth paths lo hi stage j ∧ M.app r j ≠ U.id
  · obtain ⟨A,m,ranks,bank,arms⟩ := narrow_signed_node_scans IB IL IR DL DR Qprod hn sN M0
      (future stage sN (not_self M stage)) overlap
    obtain ⟨j,res,neq⟩ := active
    obtain ⟨i,im,_⟩ := bank.rank.onto j ((bank.read j).mpr ⟨insertion_residue_row hn M0.tree sN res,res,neq⟩)
    have act {F : GroupCode M} {g df l' r' c p' q' os : M.obj}
        (IF : LiteralInclusion F U g) (D : MetricCuts F df)
        (side : (F = L ∧ df = d) ∨ (F = R ∧ df = e))
        (S : SignedSymNodeScans M F df Q n m ranks l r costs l' r' c p' q' os) :
        ∃ pat ps charge newTotals marks',
          LocalCertifiedPivotOutput M seed l U.id n N depth paths lo hi caps stage Box Good
            r q costs totals pat ps charge newTotals marks' := by
      obtain ⟨pivot,pat,ps,charge,newTotals,marks',box,gd,rows,raw,md,read,prior,still⟩ :=
        certified_selected_raw_successor IB IF D Qprod hn sN im H before seedMap futureSeed processed
          reserve oldCap overlap side bank S
      have edge : RawCertifiedPivotEdge M seed l U.id M.omega M.empty M.one N depth paths lo hi n caps stage
          (PackPivot M r q costs totals) (PackPivot M pat ps charge newTotals) := .inl ⟨_,pivot,raw⟩
      exact ⟨pat,ps,charge,newTotals,marks',box,gd,edge,md,
        ⟨_,(M.mem_succ _ _).mpr (.inl rows.chosenIn),read⟩,edge.nextCap,prior,still⟩
    rcases arms with ⟨l',r',c,p',q',os,S⟩ | ⟨l',r',c,p',q',os,S⟩
    · exact act IL DL (.inl ⟨rfl,rfl⟩) S
    · exact act IR DR (.inr ⟨rfl,rfl⟩) S
  · have inactive := (raw_inactive_pivot_node_iff hn sN M0.tree M0.rightWord).mpr
      (fun j rs => Classical.byContradiction (fun bad => active ⟨j,rs,bad⟩))
    obtain ⟨marks',box,gd,raw,md,read,still⟩ := certified_inactive_raw_successor IB.sub hn sN H before
      seedMap futureSeed processed reserve oldCap inactive
    have edge : RawCertifiedPivotEdge M seed l U.id M.omega M.empty M.one N depth paths lo hi n caps stage
        (PackPivot M r q costs totals) (PackPivot M r q costs totals) := .inr raw
    exact ⟨r,q,costs,totals,marks',box,gd,edge,md,⟨n,(M.mem_succ _ _).mpr (.inr rfl),read⟩,
      edge.nextCap,fun _ _ _ _ => ⟨rfl,rfl⟩,still⟩

end IU16410.DouchaMixed
