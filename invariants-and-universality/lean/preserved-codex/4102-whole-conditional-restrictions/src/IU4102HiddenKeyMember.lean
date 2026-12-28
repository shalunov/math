import IU4102HiddenKeyVisible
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

open IU4101OrderedNumericWords IU4101MixedLookup IU4101LowerFamilyPlacement
open Hidden

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i j c c' p p' q q' : M.obj} {m n l r U V' : N M}
variable {a b u z : N M}

theorem witness_both (act : Actual s h D₀) (hd : M.mem d s.P.X)
    (post : IU4102.succ i j) {high : N M} (ja : (∃ l, l < lo high) → M.mem j s.P.a)
    (k : M.obj) (low : N M)
    (highInj : ∀ l r, l < lo high → r < lo high → l ≠ r → look high l ≠ look high r) :
    ∃ W, (∀ l, l < lo low → Marks s d k i (hi (term (bookOf s h) d k (look low l))) W) ∧
      ∀ V, (∀ x, Occurs s d (rankIndex s.P i) W x → Occurs s d (rankIndex s.P i) V x) →
      ∀ l r, l < lo high → r < lo high → trial s d j (look high l) V = trial s d j (look high r) V → l = r := by
  obtain ⟨L,_,marks⟩ := lower_markers s h (alphabet (bookOf s h) d k) d k i low
  have tests (l : N M) (hl : l < lo low) :
      Marks s d k i (hi (term (bookOf s h) d k (look low l))) L :=
    marks _ hl (over_alphabet s h _ _ _)
  by_cases any : ∃ l, l < lo high
  · obtain ⟨A,_,sep⟩ := upper_witness s hd (ja any) post (alphabet (bookOf s h) d i)
      high (fun l r hl hr ne e => highInj _ _ hl hr ne ((whole_unique s h act hd (ja any) post).mp e))
    refine ⟨append A L,fun l hl t ht => occurs_append s (tests _ hl t ht),?_⟩
    intro V seen l r hl hr e
    have cover : ∀ x, Occurs s d (rankIndex s.P i) A x → Occurs s d (rankIndex s.P i) V x := by
      rintro _ ⟨y,hy,rfl⟩
      exact seen _ ⟨y,tll hy (append_left A L).1,congrArg
        (symbolAt s.P s.B s.C s.E d (rankIndex s.P i)) ((append_left A L).2 y hy)⟩
    exact Classical.byContradiction fun no => sep V cover _ _ hl hr no e
  exact ⟨L,tests,fun _ _ l _ hl => (any ⟨l,hl⟩).elim⟩

/-- Members of existing infinite classes, for either of the two
subalphabets. All four finite lists and the avoidance bound are internal. -/
theorem hidden_member (act : Actual s h D₀) (table : HiddenLookup h.table)
    (hd : M.mem d s.P.X) (ia : M.mem i s.P.a)
    (pr : IU4102.succ k i) (post : IU4102.succ i j)
    {high : N M} (ja : (∃ l, l < lo high) → M.mem j s.P.a)
    (sub : M.sub H (alphabet (bookOf s h) d k))
    (priv : ∃ x, M.mem x (alphabet (bookOf s h) d k) ∧ ¬ M.mem x H)
    (m low downBits upBits bound : N M)
    (off : ∀ l, l < lo low → ¬ Over s H d k (hi (term (bookOf s h) d k (look low l))))
    (lowInj : ∀ l r, l < lo low → r < lo low → l ≠ r → look low l ≠ look low r)
    (highInj : ∀ l r, l < lo high → r < lo high → l ≠ r → look high l ≠ look high r) :
    ∃ n : N M, bound < n ∧ Siblings M.omega s.P.a s.L s.W i m.v n.v ∧ Restricted s H d d k i m n ∧
      (∀ l, l < lo low → answer s h d k i n (look low l) = IU823FO.bool (look downBits l)) ∧
      ∀ l, l < lo high → answer s h d i j (look high l) n = IU823FO.bool (look upBits l) := by
  let u := rankIndex s.P k
  let z := rankIndex s.P i
  let a := full s d i m
  obtain ⟨W,marks,sep⟩ := witness_both s h act hd post ja k low highInj
  obtain ⟨b,cut,body,hits⟩ := make_body s h ia pr priv m low W off
  obtain ⟨sr,rr⟩ := full_ranks s ia pr d m
  have bs := body.source.trans sr
  have br := body.target.trans rr
  have au := (adj_self s hd ia pr).au
  let L := fun l => term (bookOf s h) d k (look low l)
  let f := fun l => lower s d u z b cut (L l)
  let g := fun l => upper s d j b cut (look high l)
  have df : Inside f := graph_exists (lower_code s d u z b cut
    (prepared_term_code s h d k ((Num.const low).look (Num.norm (V.root M)))))
  have dg : Inside g := graph_exists (upper_code s d j b cut ((Num.const high).look (Num.norm (V.root M))))
  let value := fun l => lo (hi (oldTriple (full s d i l) cut))
  have ok : Inside value := graph_exists
    ((old_triple_code (all_packet_code s.P s.L s.W s.B s.C s.E (V.const d) (V.const i)
      (Num.norm (V.root M))) (Num.const cut)).hi.lo)
  let limit' := cp (triples b) (stack value (S bound))
  have test (n : N M) (hn : limit' < n) (l : N M) (hl : l < lo low) :=
    Body.lower_test s au bs br body (L:=L l) (hits l hl) (llt (cpL _ _) hn)
  have ls (n : N M) (hn : limit' < n) (l r : N M) (hl : l < lo low) (hr : r < lo low)
      (eq : Hidden.eval n (f l) = Hidden.eval n (f r)) : l = r := by
    obtain ⟨lab,same⟩ := (test n hn l hl).2 (L r) eq
    have e := tests_separate s h act hd ia pr (n:=look low r) (marks _ hl) same lab
    exact Classical.byContradiction fun ne => lowInj _ _ hl hr ne e
  have hs (n : N M) (_ : limit' < n) (l r : N M) (hl : l < lo high) (hr : r < lo high)
      (eq : Hidden.eval n (g l) = Hidden.eval n (g r)) : l = r := by
    rw [show Hidden.eval n (g l) = _ from eval_upper s d j b cut (look high l) n,
      show Hidden.eval n (g r) = _ from eval_upper s d j b cut (look high r) n,
      refilled_word] at eq
    exact sep _ (Body.last_word s body _) l r hl hr (edge_inj eq).2.2
  have mix (n l r : N M) (_ : l < lo low) (hr : r < lo high) :
      Hidden.eval n (f l) ≠ Hidden.eval n (g r) := by
    intro eq
    rw [show Hidden.eval n (f l) = _ from eval_lower s au bs br d cut (L l) n,
      show Hidden.eval n (g r) = _ from eval_upper s d j b cut (look high r) n] at eq
    have e := congrArg (rank s.P.I) (edge_inj eq).1
    rw [(rank_index_actual ia).1,(rank_index_actual (ja ⟨_,hr⟩)).1] at e
    exact no_loop j (e ▸ post)
  obtain ⟨n,hn,left,right⟩ := Hidden.schedule table df dg (lo low) (lo high) downBits upBits limit'
    (fun n hn l hl => (test n hn l hl).1) (fun n _ l _ => Body.upper_large s body j (look high l) n)
    ls hs mix
  obtain ⟨ms,mr,par,_⟩ := refilled b cut n
  obtain ⟨l,sib,eq,out,in'⟩ := place_physical s h act hd ia pr m
    ⟨ms.trans bs,mr.trans br⟩ (par.trans body.par) (Body.refill_distinct s body n)
  obtain ⟨cls,num⟩ := Body.placed s h hd ia pr sub body sib eq
  refine ⟨l,?_,sib,cls,?_,?_⟩
  · apply (split_lt bound l).resolve_right
    intro le
    have bound' := IU4101LookupBank.stack_traces_bound ok (ltS.mpr le)
    have small : value l < n := llt (ll bound' (cpR _ _)) hn
    exact nlt (show n ≤ value l by unfold value; rw [num]; exact leP _ _) small
  · intro y hy
    rw [out]
    have e := left y hy
    rw [show Hidden.eval n (f y) = _ from eval_lower s au bs br d cut (L y) n] at e
    exact e
  intro y hy
  rw [in' j (ja ⟨y,hy⟩) post]
  have e := right y hy
  rw [show Hidden.eval n (g y) = _ from eval_upper s d j b cut (look high y) n] at e
  exact e

theorem hidden_links (act : Actual s h D₀) (table : HiddenLookup h.table)
    (hd : M.mem d s.P.X) (ia : M.mem i s.P.a)
    (pr : IU4102.succ k i) (post : IU4102.succ i j)
    {high : N M} (ja : (∃ l, l < lo high) → M.mem j s.P.a)
    (sub : M.sub H (alphabet (bookOf s h) d k))
    (priv : ∃ x, M.mem x (alphabet (bookOf s h) d k) ∧ ¬ M.mem x H)
    (m low downBits upBits bound : N M)
    (off : ∀ l, l < lo low → ¬ Over s H d k (hi (term (bookOf s h) d k (look low l))))
    (lowInj : ∀ l r, l < lo low → r < lo low → l ≠ r → look low l ≠ look low r)
    (highInj : ∀ l r, l < lo high → r < lo high → l ≠ r → look high l ≠ look high r) :
    ∃ n : N M, bound < n ∧ Siblings M.omega s.P.a s.L s.W i m.v n.v ∧ Restricted s H d d k i m n ∧
      (∀ l, l < lo low → (LinkBit (prepared (bookOf s h) d) i n.v (look low l).v ↔
        IU823FO.bool (look downBits l) = 1)) ∧
      ∀ l, l < lo high → (LinkBit (prepared (bookOf s h) d) j (look high l).v n.v ↔
        IU823FO.bool (look upBits l) = 1) := by
  obtain ⟨n,fresh,sib,cls,down,up⟩ :=
    hidden_member s h act table hd ia pr post ja sub priv m low downBits upBits bound off lowInj highInj
  refine ⟨n,fresh,sib,cls,fun l hl => ?_,fun l hl => ?_⟩
  · rw [link_answer s h act ia pr,down _ hl]
  rw [link_answer s h act (ja ⟨_,hl⟩) post,up _ hl]

#print axioms witness_both
#print axioms hidden_member
#print axioms hidden_links
end IU4102PreparedSplit
