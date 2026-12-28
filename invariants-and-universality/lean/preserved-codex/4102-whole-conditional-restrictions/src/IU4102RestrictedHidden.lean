import IU4102RestrictedPlacement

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
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i c c' p p' q q' : M.obj} {m n l r U V' : N M}

open IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
variable {a b u z j : N M}

open IU4101PhysicalCandidate IU4101OrdinalWords IU4101LimitActualPath IU4101TwoSortStage

/-- Remove all private triples, then place a single fresh private triple. -/
def visiblePart (s : Setting M) (H d : M.obj) (u a : N M) :=
  let w := keptAt s H d u a
  tab (lo w) (fun j => oldTriple a (look w j))

theorem visible_read (H d : M.obj) (u a : N M) :
    lo (visiblePart s H d u a) = lo (keptAt s H d u a) ∧
    ∀ j, j < lo (keptAt s H d u a) →
      look (visiblePart s H d u a) j = oldTriple a (look (keptAt s H d u a) j) := by
  let w := keptAt s H d u a
  have ok : Inside (fun j => oldTriple a (look w j)) :=
    graph_exists ((Num.const (triples a)).look ((Num.const w).look (Num.norm (V.root M))))
  exact ⟨lo_tab _ _,fun _ hj => look_tab ok hj⟩

theorem visible_distinct (dist : Distinct s.P s.B s.C s.E d u (triples a))
    (priv : ¬ M.mem (keyAt s.P s.B s.C s.E d u b) H) :
    Distinct s.P s.B s.C s.E d u (snoc (visiblePart s H d u a) b) := by
  let w := keptAt s H d u a
  let v := visiblePart s H d u a
  obtain ⟨len,rd⟩ := visible_read s H d u a
  have old (j : N M) (hj : j < lo v) :
      M.mem (keyAt s.P s.B s.C s.E d u (look v j)) H := by
    unfold v
    rw [rd j (len ▸ hj)]
    exact (kept_old s H d u a (len ▸ hj)).2
  intro i j hi hj ne eq
  rw [snoc_len] at hi hj
  rcases ltS.mp hi with rfl|li <;> rcases ltS.mp hj with rfl|lj
  · exact ne rfl
  · rw [snoc_read_last,snoc_read_old _ _ lj] at eq
    exact priv (eq.symm ▸ old _ lj)
  · rw [snoc_read_last,snoc_read_old _ _ li] at eq
    exact priv (eq ▸ old _ li)
  rw [snoc_read_old _ _ li,snoc_read_old _ _ lj,rd _ (len ▸ li),rd _ (len ▸ lj)] at eq
  have inc := increasing_positions (kept_by_code s H d u a) (lo (triples a))
  have neq : look w i ≠ look w j := by
    rcases IU823FO.total i j with (same|lt)|lt
    · exact (ne same).elim
    · exact ne_of_lt (inc _ _ lt (len ▸ lj))
    exact Ne.symm (ne_of_lt (inc _ _ lt (len ▸ li)))
  exact dist _ _ (kept_old s H d u a (len ▸ li)).1 (kept_old s H d u a (len ▸ lj)).1 neq eq

theorem kept_all_but_last (len : lo (triples b) = S l)
    (on : ∀ j, j < l → KeptBy s H d u b j) (off : ¬ KeptBy s H d u b l) :
    lo (keptAt s H d u b) = l ∧ ∀ j, j < l → look (keptAt s H d u b) j = j := by
  unfold keptAt
  rw [len,pos_succ (kept_by_code s H d u b),ite_eq_right off]
  exact all_positions (kept_by_code s H d u b) l on

theorem restricted_hidden (hd : M.mem d s.P.X) (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (sub : M.sub H (alphabet (bookOf s h) d k))
    (priv : ¬ M.mem (keyAt s.P s.B s.C s.E d (rankIndex s.P k) b) H) (m : N M) :
    let a := full s d i m
    let j := lo (keptAt s H d (rankIndex s.P k) a)
    ∃ n, Restricted s H d d k i m n ∧ lo (hi (oldTriple (full s d i n) j)) = lo (hi b) := by
  let u := rankIndex s.P k
  let z := rankIndex s.P i
  let a := full s d i m
  let w := keptAt s H d u a
  let v := visiblePart s H d u a
  obtain ⟨n,sib,eq⟩ := put_code s ia pr m (integer a) (main a) (snoc v b)
    (visible_distinct s (full_distinct s ia pr d m) priv)
  let c := full s d i n
  obtain ⟨sc,mainEq,len,atJ⟩ := realize_code_fields s (full_ranks s ia pr d n) eq
  have plen := (visible_read s H d u a).1
  have length : lo (triples c) = S (lo w) := len.trans ((snoc_len v b).trans (congrArg S plen))
  have last := atJ (lo w) (by change lo w < lo (triples c); rw [length]; exact next _)
  have endEq : look (snoc v b) (lo w) = b := by
    rw [show lo w = lo v from plen.symm,snoc_read_last]
  rw [endEq] at last
  have on (j : N M) (hj : j < lo w) :
      TripleMatch s H d d u z a c (look w j) j := by
    have e := atJ j (show j < lo (triples c) by rw [length]; exact ltS.mpr (.inr hj))
    rw [snoc_read_old _ _ (show j < lo v from plen.symm ▸ hj)] at e
    have read : look v j = oldTriple a (look w j) := (visible_read s H d u a).2 _ hj
    rw [read] at e
    exact ⟨e.1.symm,e.2.1.symm,match_self s (adj_self s hd ia pr) sub
      (IU4101Lock.cross_reverse e.2.2)⟩
  have keep : ∀ j, j < lo w → KeptBy s H d u c j := by
    intro j hj
    unfold KeptBy
    rw [← (on j hj).1]
    exact (kept_old s H d u a hj).2
  have off : ¬ KeptBy s H d u c (lo w) := by
    change ¬ M.mem (symbolAt s.P s.B s.C s.E d (rankIndex s.P k)
      (lo (oldTriple (full s d i n) (lo w)))) H
    rw [last.1]
    exact priv
  obtain ⟨count,read⟩ := kept_all_but_last s length keep off
  have parent := parent_same s ia pr sib H d
  refine ⟨n,restricted_of_fields s ia pr ⟨sc.symm,parent.1,parent.2,
    match_self s (adj_self s hd ia pr) sub (IU4101Lock.cross_reverse mainEq),count.symm,?_⟩,last.2.1⟩
  intro j hj
  change TripleMatch s H d d u z a c (look w j) (look (keptAt s H d u c) j)
  rw [read _ hj]
  exact on _ hj

theorem restricted_many (hd : M.mem d s.P.X) (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (sub : M.sub H (alphabet (bookOf s h) d k))
    (priv : ∃ x, M.mem x (alphabet (bookOf s h) d k) ∧ ¬ M.mem x H) (m bound : N M) :
    ∃ n, bound ≤ n ∧ Restricted s H d d k i m n := by
  obtain ⟨x,hx,out⟩ := priv
  obtain ⟨l,rfl⟩ := (alphabet_members _ _ _ _ _ _ _).mp hx
  let j := lo (keptAt s H d (rankIndex s.P k) (full s d i m))
  let f := fun n => lo (hi (oldTriple (full s d i n) j))
  have ok : Inside f := graph_exists
    (((all_packet_code s.P s.L s.W s.B s.C s.E (V.const d) (V.const i)
      (Num.norm (V.root M))).hi.hi.hi.hi.hi.hi.look (Num.const j)).hi.lo)
  let value := S (stack f bound)
  let b := cp l (cp value 0)
  have priv' : ¬ M.mem (keyAt s.P s.B s.C s.E d (rankIndex s.P k) b) H := by
    unfold b
    rwa [keyAt,lo_cp]
  obtain ⟨n,hid,eq⟩ := restricted_hidden s h hd ia pr sub priv' m
  have ev : f n = value := eq.trans (by unfold b; rw [hi_cp,lo_cp])
  exact ⟨n,(IU823FO.total bound n).resolve_right fun hn =>
    nlt (IU4101LookupBank.stack_traces_bound ok hn) (by rw [ev]; exact next _),hid⟩

#print axioms visible_distinct
#print axioms restricted_hidden
#print axioms restricted_many
end IU4102PreparedSplit
