import IU4102RestrictedHidden
import IU4102RestrictedWitness
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
open IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
open IU4101PhysicalCandidate IU4101OrdinalWords IU4101LimitActualPath IU4101TwoSortStage
open IU4101DualSuccessorPlacement IU4101RankLabelledDemands IU4101FirstSuccessorRestriction IU4101FiniteRenderBorel
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 48000000
set_option maxRecDepth 17000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i c c' p p' q q' : M.obj} {m n l r U V' : N M}
variable {a b u z j : N M}

open IU4101MarkerOwnership IU4101CanonicalRawPoint

/-- Actual row requests on an arbitrary subalphabet admit one separating
word even when the number of requested slots is nonstandard. -/
theorem upper_witness (hd : M.mem d s.P.X) (ia : M.mem i s.P.a)
    (pr : IU4102.succ k i) (H : M.obj) (up : N M)
    (distinct : ∀ x y, x < lo up → y < lo up → x ≠ y →
      ¬ Restricted s H d d k i (look up x) (look up y)) :
    ∃ W, Over s H d k W ∧ ∀ V,
      (∀ x, Occurs s d (rankIndex s.P k) W x → Occurs s d (rankIndex s.P k) V x) →
      ∀ x y, x < lo up → y < lo up → x ≠ y →
        trial s d i (look up x) V ≠ trial s d i (look up y) V := by
  let f := fun z : N M => if Over s H d k (hi z) then trial s d i (look up (lo z)) (hi z) else 0
  have code : Inside f := by
    let z := Num.norm (V.root M)
    exact graph_exists (Num.cond (over_code s H d k z.hi)
      (trial_code s d i ((Num.const up).look z.lo) z.hi) (Num.const 0))
  obtain ⟨b,cut⟩ := IU4101LookupSeparation.finite_visible_restriction code (lo up)
  let r := rankIndex s.P k
  let P := fun j => M.mem (symbolAt s.P s.B s.C s.E d r j) H
  have dp : TestCode P := fun j => (symbol_at_code s.P s.B s.C s.E
    (V.const d) (Num.const r) j).mem (V.const H)
  let W := positions P b
  refine ⟨W,fun j hj => ((member_positions dp b _).mp ⟨j,hj,rfl⟩).2,?_⟩
  intro V hit x y hx hy ne eq
  have agree (U : N M) (hu : U < b) : f (cp x U) = f (cp y U) := by
    simp only [f,hi_cp,lo_cp]
    split
    next ok =>
      apply trial_subword s ia pr (U:=U) (V':=U) ⟨rfl,fun _ _ => rfl⟩
        (a:=V) (b:=V) ⟨rfl,fun _ _ => rfl⟩ _ eq
      rintro _ ⟨j,hj,rfl⟩
      obtain ⟨l,hl,read⟩ := (member_positions dp b (look U j)).mpr
        ⟨llt (look_le_self U j) hu,ok j hj⟩
      exact hit _ ⟨l,hl,congrArg (symbolAt s.P s.B s.C s.E d r) read⟩
    exact rfl
  apply distinct x y hx hy ne
  intro U V' on test
  have both := (cut x y hx hy).mp agree U
  simp only [f,hi_cp,lo_cp,ite_eq_left on] at both
  exact both.trans (trial_alias s hd ia pr test _)

theorem prepared_term_code (d k : M.obj) {m : Γ → N M} (dm : Num A m) :
    Num A (fun t => term (bookOf s h) d k (m t)) :=
  lower_view_code s.P s.L s.W s.B s.C s.E (V.const _) (V.const d) (V.const k) dm

theorem lower_markers (H d k i : M.obj) (low : N M) :
    ∃ W, (∀ x, Occurs s d (rankIndex s.P i) W x → ∃ a,
      M.mem (symbolAt s.P s.B s.C s.E d (rankIndex s.P k) a) H ∧
      x = markAt s.P s.B s.C s.E d (rankIndex s.P k) (rankIndex s.P i) a) ∧
      ∀ m, m < lo low →
      let U := hi (term (bookOf s h) d k (look low m))
      Over s H d k U → ∀ j, j < lo U →
        Occurs s d (rankIndex s.P i) W
          (markAt s.P s.B s.C s.E d (rankIndex s.P k) (rankIndex s.P i) (look U j)) := by
  let r := rankIndex s.P k
  let z := rankIndex s.P i
  let P := fun j => M.mem (symbolAt s.P s.B s.C s.E d r j) H
  have dp : TestCode P := fun j => (symbol_at_code s.P s.B s.C s.E
    (V.const d) (Num.const r) j).mem (V.const H)
  let f := fun m => hi (term (bookOf s h) d k (look low m))
  have fc : Inside f := graph_exists
    (prepared_term_code s h d k ((Num.const low).look (Num.norm (V.root M)))).hi
  let b := S (stack f (lo low))
  let w := positions P b
  let g := fun j => markName s.P r z (look w j)
  have gc : Inside g := graph_exists (mark_name_code s.P (Num.const r) (Num.const z)
    ((Num.const w).look (Num.norm (V.root M))))
  let W := tab (lo w) g
  have len : lo W = lo w := lo_tab _ _
  refine ⟨W,?_,?_⟩
  · rintro _ ⟨j,hj,rfl⟩
    have ok : j < lo w := len ▸ hj
    exact ⟨look w j,((member_positions dp b _).mp ⟨j,ok,rfl⟩).2,
      congrArg (symbolAt s.P s.B s.C s.E d z) (look_tab gc ok)⟩
  intro m hm U on j hj
  have small : look U j < b := ltS.mpr (ll (look_le_self U j)
    (IU4101LookupBank.stack_traces_bound fc hm))
  obtain ⟨l,hl,read⟩ := (member_positions dp b (look U j)).mpr ⟨small,on j hj⟩
  refine ⟨l,len.symm ▸ hl,?_⟩
  rw [look_tab gc hl]
  unfold g w
  rw [read]
  rfl

def Marks (s : Setting M) (d k i : M.obj) (U W : N M) :=
  ∀ j, j < lo U → Occurs s d (rankIndex s.P i) W
    (markAt s.P s.B s.C s.E d (rankIndex s.P k) (rankIndex s.P i) (look U j))

theorem render_tests (hd : M.mem d s.P.X) (ia : M.mem i s.P.a)
    (pr : IU4102.succ k i) {W : N M}
    (tests : Marks s d k i U W)
    (eq : render s d (rankIndex s.P k) (rankIndex s.P i) U W =
      render s d (rankIndex s.P k) (rankIndex s.P i) V' W) :
    ∀ j, j < lo U → j < lo V' →
      symbolAt s.P s.B s.C s.E d (rankIndex s.P k) (look U j) =
      symbolAt s.P s.B s.C s.E d (rankIndex s.P k) (look V' j) := by
  let u := rankIndex s.P k
  let z := rankIndex s.P i
  have adj := adj_self s hd ia pr
  intro j hj hj'
  obtain ⟨l,hl,e⟩ := tests j hj
  have same := congrArg (fun w => look w l) eq
  rw [(render_read s d u z U W).2 l hl,(render_read s d u z V' W).2 l hl] at same
  have digit := congrArg (fun y => look (hi y) j) same
  have rd := atom_read s adj.au adj.av adj.pr
  have obs := (marker_observation s adj.au adj.av adj.pr e).2
  rw [(rd d U _).2.2.2 _ hj,(rd d V' _).2.2.2 _ hj',obs,obs,ite_eq_left rfl] at digit
  exact Classical.byContradiction fun no => nz (digit.trans (ite_eq_right (Ne.symm no)))

theorem tests_separate (act : Actual s h D₀) (hd : M.mem d s.P.X) (ia : M.mem i s.P.a)
    (pr : IU4102.succ k i) {W : N M}
    (tests : Marks s d k i (hi (term (bookOf s h) d k m)) W)
    (eq : render s d (rankIndex s.P k) (rankIndex s.P i) (hi (term (bookOf s h) d k m)) W =
      render s d (rankIndex s.P k) (rankIndex s.P i) (hi (term (bookOf s h) d k n)) W)
    (lab : lo (term (bookOf s h) d k m) = lo (term (bookOf s h) d k n)) :
    m = n := by
  have ka := s.trees.height.1 _ ia _ (IU4103.succMem pr)
  have common : Common s.P s.B s.C s.E d (rankIndex s.P k)
      (term (bookOf s h) d k m) (term (bookOf s h) d k n) :=
    ⟨lab,render_tests s hd ia pr tests eq⟩
  by_cases pre : ∃ u, IU4102.succ u k
  · obtain ⟨u,g⟩ := pre
    exact low_successor s h ka g common
  obtain ⟨e,ar⟩ := rank_index_actual (P:=s.P) ka
  by_cases z : IU4102.void k
  · exact low_zero s h act hd ar (e.symm ▸ z) (by rw [e]; exact common)
  exact low_limit s h ar (by rw [e]; exact ⟨z,pre⟩) (by rw [e]; exact common)

#print axioms upper_witness
#print axioms lower_markers
#print axioms render_tests
#print axioms tests_separate
end IU4102PreparedSplit
