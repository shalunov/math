import IU4102PreparedSplitLimit
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101MarkerSpine
open IU4101CanonicalRawPoint IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101NumericBorel IU4101LimitActualPath
open IU4101PhysicalLabelWord IU4101PhysicalRecordRestriction IU4101RenderedRestrictionWords
open IU4101OrderedNumericWords IU4101TwoSortStage IU4101UpperFieldRoster IU4101ParentWordLift
open IU4101OrdinalWords IU4101SuccessorRecords IU4101PhysicalCandidate IU4101PhysicalPacketRoster
open IU4101OrdinalRecordRoster IU4101FreeSlotAction IU4101LimitMarkerDigits Classical
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M) {d t i v : M.obj} {r k j a b : N M}

/-- Every digit of a displayed word lies in the target alphabet. -/
def Supported (s : Setting M) (d t : M.obj) (r u : N M) :=
  ∀ j : N M, j < lo u → M.mem (symbolAt s.P s.B s.C s.E d r (look u j)) (Alphabet s.P s.B s.C s.E t r)

theorem supported_code (d t : M.obj) (r : N M) {u : Γ → N M} (du : Num A u) :
    D A (fun x => Supported s d t r (u x)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt du.up.lo).imp ((symbol_at_code s.P s.B s.C s.E (V.const d) (Num.const r)
    (du.up.look j)).mem (V.const (Alphabet s.P s.B s.C s.E t r)))

theorem supported_part (ok : Supported s d t r a)
    (sub : ∀ x, Hits b x → Hits a x) : Supported s d t r b := by
  intro u hu
  obtain ⟨p,hp,eq⟩ := sub _ ⟨u,hu,rfl⟩
  exact eq ▸ ok p hp

theorem supported_prefix (ok : Supported s d t r (physicalWord s.P a)) (hj : j ≤ lo (triples a)) :
    Supported s d t r (wordPrefix s.P a j) := by
  let F := fun i => Supported s d t r (wordPrefix s.P a i)
  have dc : TestCode F := fun i => supported_code s d t r (word_prefix_code s.P (Num.const a) i)
  refine descend dc ?_ ok hj
  intro k _ e
  unfold F at e
  rw [word_prefix_succ] at e
  exact supported_part s e fun _ p => hits_left _ (older_snoc _ p)

theorem supported_main (ok : Supported s d t r (physicalWord s.P a)) :
    Supported s d t r (main a) := by
  have h := supported_prefix s ok (zle _)
  rw [word_prefix_zero,initialWord] at h
  split at h
  · exact h
  exact supported_part s h fun _ p => hits_right _ p

theorem supported_field (ok : Supported s d t r (physicalWord s.P a)) (hj : j < lo (triples a)) :
    Supported s d t r (hi (hi (oldTriple a j))) := by
  have h := supported_prefix s ok (Sle.mpr hj)
  rw [word_prefix_succ] at h
  exact supported_part s h fun _ p => hits_right _ p

theorem supported_word (ok : Supported s d t r a) :
    Word (Alphabet s.P s.B s.C s.E t r) (lo a) (wordAt s.P s.B s.C s.E d r a) := by
  have read := word_at_spec s.P s.B s.C s.E d r a
  refine ⟨read.1.1,?_⟩
  intro x hx
  let j : N M := ⟨x,IU311Internal.bounded_nat (lo a) x hx⟩
  rw [read.2 x hx,show asN M x = j from asN_v j]
  exact ok j hx

/-- A real record transfers with its original keys and triples, even
when only the letters in its particular word are shared. -/
theorem record_across (same : SameAt s d t (sRank a))
    (ok : Supported s d t (rRank a) (physicalWord s.P a))
    (leg : LogicalRecord s.P s.B s.C s.E d (sRank a) (rRank a) (realize s.P s.B s.C s.E d a)) :
    LogicalRecord s.P s.B s.C s.E t (sRank a) (rRank a) (realize s.P s.B s.C s.E d a) := by
  let u := triplesAt s.P s.B s.C s.E d (sRank a) (rRank a) (triples a)
  have tr : TripleTable s.P s.B s.C s.E d (sRank a) (rRank a) (lo (triples a)) u := by
    obtain ⟨m,n,w,p,F,_,tab,eq⟩ := leg
    obtain ⟨len,ev⟩ := op_inj (op_inj (op_inj eq).2).2
    have l : lo (triples a) = p := N.ext len
    have e : u = F := ev
    rwa [l,e]
  refine ⟨integer a,lo (main a),_,lo (triples a),u,supported_word s (supported_main s ok),
    ⟨tr.1,?_,tr.2.2⟩,rfl⟩
  intro x hx
  let j : N M := ⟨x,IU311Internal.bounded_nat (lo (triples a)) x hx⟩
  have rd := (triples_read s.P s.B s.C s.E d (sRank a) (rRank a) (triples a)).2 x hx
  rw [show asN M x = j from asN_v j] at rd
  have key : M.mem (keyAt s.P s.B s.C s.E d (sRank a) (oldTriple a j))
      (Alphabet s.P s.B s.C s.E t (sRank a)) := by
    unfold SameAt at same
    rw [← same]
    exact (alphabet_members _ _ _ _ _ _ _).mpr ⟨_,rfl⟩
  exact ⟨_,lo (hi (oldTriple a j)),_,_,key,supported_word s (supported_field s ok (j:=j) hx),rd⟩

theorem record_at_split (va : M.mem v s.P.a) (pr : IU4102.succ i v)
    (pre : Below (bookOf s h) d t v) (on : OnShared (bookOf s h) d t v k) :
    LogicalRecord s.P s.B s.C s.E t (beforeRank s.P (rankIndex s.P v)) (rankIndex s.P v)
      (realize s.P s.B s.C s.E d (full s d v k)) := by
  have op := (onShared_iff _).mp on
  have nv : ¬ IU4102.void v := fun z => z _ (IU4103.succMem pr)
  have nl : ¬ IU4102.lim v := fun z => z.2 ⟨_,pr⟩
  simp only [width,letter,term,alphabet,bookOf,lowerView,ite_eq_right nv,ite_eq_right nl,hi_cp] at op
  obtain ⟨_,sr,rr,leg⟩ := (packet_roster_actual (P:=s.P) (B:=s.B) (C:=s.C) (E:=s.E) (D:=d)
    s.trees).2 v va k
  have same : SameAt s d t (sRank (full s d v k)) := by
    rw [(full_ranks s va pr d k).1]
    exact pre _ (IU4103.succMem pr)
  have ok : Supported s d t (rRank (full s d v k)) (physicalWord s.P (full s d v k)) := by
    rw [(full_ranks s va pr d k).2]
    exact op
  have tr := record_across s same ok leg
  unfold full at tr
  rwa [sr,rr] at tr

theorem free_shared (va : M.mem v s.P.a) (pr : IU4102.succ i v)
    (pre : Below (bookOf s h) d t v) (free : unaddressed s.P.a s.L v) (k : N M) :
    Matched (bookOf s h) d t v k ↔ OnShared (bookOf s h) d t v k := by
  refine ⟨fun ⟨_,p⟩ => same_onShared _ p,?_⟩
  intro on
  obtain ⟨l,el⟩ := ranked_record_onto (record_at_split s h va pr pre on)
  refine ⟨l,(successor_display s h pr d t k l).mpr ?_⟩
  let r := rankIndex s.P v
  have ar : active s.P r := (rank_index_actual va).2
  have prec := before_rank_actual ar s.trees.height ((rank_index_actual va).1.symm ▸ pr)
  rw [all_packet_free free,all_packet_free free]
  unfold full at el
  rw [all_packet_free free] at el
  obtain ⟨a₁,a₂,pa,_,_⟩ := packet_at_fields s.P s.B s.C s.E d r k (noParent M)
  obtain ⟨b₁,b₂,pb,fb,_⟩ := packet_at_fields s.P s.B s.C s.E t r l (noParent M)
  have pi := display (a₁.trans b₁.symm) (a₂.trans b₂.symm)
    (by rw [a₁]; exact prec.2) (by rw [a₂]; exact ar)
    (by rw [a₁,a₂]; exact .inl (by rw [prec.1,(rank_index_actual va).1]; exact pr))
    (no_parent pa pb) (fb.trans el).symm
  rwa [a₂] at pi

#print axioms record_across
#print axioms record_at_split
#print axioms free_shared
end IU4102PreparedSplit
