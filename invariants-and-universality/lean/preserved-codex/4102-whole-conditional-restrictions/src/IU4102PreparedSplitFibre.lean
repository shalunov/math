import IU4102PreparedSplitSuccessor

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101MarkerSpine
open IU4101CanonicalRawPoint IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101LimitActualPath
open IU4101PhysicalLabelWord IU4101PhysicalRecordRestriction IU4101RenderedRestrictionWords
open IU4101OrdinalWords IU4101SuccessorRecords IU4101PhysicalCandidate IU4101PhysicalPacketRoster
open IU4101OrdinalRecordRoster IU4101FreeSlotAction IU4101LimitMarkerDigits
open IU4101PhysicalConeAction IU4101PhysicalChildFiber IU4101SubtreeWordSwap
open IU4101AddressedPacket IU4101FrozenAncestors IU4101ParentWordLift Classical
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M) {d t i v u f g p x : M.obj} {r k j l : N M}

theorem same_past (ua : M.mem u s.P.a) (rel : IU4102.rel s.L u j.v v)
    (kf : IU4102.val (wordBank s.W v) f k.v) (lg : IU4102.val (wordBank s.W v) g l.v)
    (fp : IU4103.past f j.v p) (gp : IU4103.past g j.v p) :
    Siblings M.omega s.P.a s.L s.W v k.v l.v := by
  obtain ⟨e,ve,_,_,inj⟩ := s.trees.words.slots _ _ _ _ ua rel (original_succ j)
  rw [word_bank_read s.trees.words ve] at kf lg
  have read (a : N M) (b : M.obj) (ba : IU4102.val e b a.v) (bp : IU4103.past b j.v p)
      (w m : M.obj) (e' : PhysicalParent M.omega s.P.a s.L s.W v a.v w m) :
      ParentStem M.omega s.P.a s.L v w j.v (pred j).v ∧ IU4102.val (wordBank s.W w) p m := by
    obtain ⟨n,q,f',p',e₀,g₀,⟨u',ua',nw,qw,sq,nt,qt⟩,ee,fa,pf,ww,pm⟩ := e'
    obtain ⟨_,jn⟩ := s.trees.spaced.noOverlap _ _ _ _ _ ua' ua nt rel
    subst n
    have same := s.trees.words.distinct _ _ _ ee ve
    subst e₀
    have same' := inj _ _ _ fa ba
    subst f'
    have same'' := IU4103.pastUnique s.P.H pf bp
    subst p'
    let a' : N M := ⟨q,qw⟩
    have je : j = S a' := N.ext (IU4103.succEq s.P.H sq (original_succ a'))
    have pe : (pred j).v = q := by rw [je,pred_s]
    rw [pe,word_bank_read s.trees.words ww]
    exact ⟨⟨u',ua',nw,qw,sq,nt,qt⟩,pm⟩
  intro w m
  constructor
  · intro hw
    obtain ⟨st,pw⟩ := read _ _ kf fp w m hw
    have st' := st
    obtain ⟨_,va,_,_,sj,_,jr⟩ := st'
    obtain ⟨b,hb,_⟩ := s.trees.words.slots _ _ _ _ va jr sj
    rw [word_bank_read s.trees.words hb] at pw
    exact ⟨_,_,_,_,_,_,st,ve,lg,gp,hb,pw⟩
  · intro hw
    obtain ⟨st,pw⟩ := read _ _ lg gp w m hw
    have st' := st
    obtain ⟨_,va,_,_,sj,_,jr⟩ := st'
    obtain ⟨b,hb,_⟩ := s.trees.words.slots _ _ _ _ va jr sj
    rw [word_bank_read s.trees.words hb] at pw
    exact ⟨_,_,_,_,_,_,st,ve,kf,fp,hb,pw⟩

theorem free_siblings (free : unaddressed s.P.a s.L v) (m n : M.obj) :
    Siblings M.omega s.P.a s.L s.W v m n := by
  have no (k r l : M.obj) : ¬ PhysicalParent M.omega s.P.a s.L s.W v k r l := by
    rintro ⟨_,_,_,_,_,_,⟨_,ua,_,_,_,ni,_⟩,_⟩
    exact free ⟨_,_,ua,ni⟩
  exact fun r l => ⟨fun p => (no m r l p).elim,fun p => (no n r l p).elim⟩

/-- Any legal record can be placed below the parent of any given slot. -/
theorem put_record (k : N M)
    (leg : LogicalRecord s.P s.B s.C s.E d (beforeRank s.P (rankIndex s.P v)) (rankIndex s.P v) x) :
    ∃ l : N M, Siblings M.omega s.P.a s.L s.W v k.v l.v ∧
      realize s.P s.B s.C s.E d (full s d v l) = x := by
  by_cases free : unaddressed s.P.a s.L v
  · obtain ⟨l,el⟩ := ranked_record_onto leg
    refine ⟨l,free_siblings s free _ _,?_⟩
    unfold full
    rw [all_packet_free free]
    exact (packet_at_fields _ _ _ _ _ _ _ _).2.2.2.1.trans el
  unfold unaddressed at free
  obtain ⟨u,m,ua,rel⟩ := Classical.byContradiction free
  have lim := (IU4103.typed s.trees.ladders.1 rel.choose_spec.1).1.2
  let j : N M := ⟨m,(s.trees.spaced.omegaSlots u ua lim m).mp ⟨_,rel⟩⟩
  obtain ⟨mg,rd⟩ := slot_word_read s.trees ua (d:=j) rel k
  have before := initial_read mg (le_of_lt (next j))
  obtain ⟨q,l,_,ch,eq,_⟩ := actual_record_child s.trees ua (n:=j) rel before.1 leg
  exact ⟨l,same_past s ua (j:=j) rel rd ch (initial_past mg (le_of_lt (next j)))
    (old_word_prefix before.1 q).2.1,eq⟩

theorem put_plain (pr : IU4102.succ i v) (k m n : N M)
    (word : Word (Alphabet s.P s.B s.C s.E d (rankIndex s.P v)) n x) :
    ∃ l : N M, Siblings M.omega s.P.a s.L s.W v k.v l.v ∧
      m ≤ lo (term (bookOf s h) d v l) ∧
      realize s.P s.B s.C s.E d (full s d v l) =
        M.ordered m.v (M.ordered (M.ordered n.v x) (M.ordered (0 : N M).v M.empty)) := by
  obtain ⟨l,par,eq⟩ := put_record s k (v:=v) (no_triples_record word m)
  have scalar : integer (full s d v l) = m := N.ext (op_inj eq).1
  refine ⟨l,par,?_,eq⟩
  have nv : ¬ IU4102.void v := fun z => z _ (IU4103.succMem pr)
  have nl : ¬ IU4102.lim v := fun z => z.2 ⟨_,pr⟩
  simp only [term,bookOf,lowerView,ite_eq_right nv,ite_eq_right nl,lo_cp]
  rw [physicalLabel,← scalar]
  exact cpL _ _

theorem successor_common_many (va : M.mem v s.P.a) (pr : IU4102.succ i v)
    (pre : Below (bookOf s h) d t v) (k bound : N M) :
    ∃ l, bound ≤ l ∧ Siblings M.omega s.P.a s.L s.W v k.v l.v ∧
      OnShared (bookOf s h) d t v l := by
  refine unbounded_of_scalar (bookOf s h) d v _ ?_ bound
  intro m
  let a := cp (0 : N M) 0
  have fs := (word_at_spec s.P s.B s.C s.E d (rankIndex s.P v) a).1
  have ft : Word (Alphabet s.P s.B s.C s.E t (rankIndex s.P v)) (lo a)
      (wordAt s.P s.B s.C s.E d (rankIndex s.P v) a) := by
    refine ⟨fs.1,?_⟩
    intro x hx
    rw [show lo a = 0 from lo_cp _ _] at hx
    exact (lt0 (⟨x,IU311Internal.bounded_nat 0 x hx⟩ : N M) hx).elim
  obtain ⟨l,par,big,eq⟩ := put_plain s h pr k m _ fs
  refine ⟨l,big,par,(successor_shared s h va pr pre l).mp (successor_match s h va pr pre ?_)⟩
  unfold AvailableRecord
  rw [eq]
  exact no_triples_record ft m

theorem successor_private_many (va : M.mem v s.P.a) (pr : IU4102.succ i v)
    (pre : Below (bookOf s h) d t v) (priv : Private (bookOf s h) d t v) (k bound : N M) :
    ∃ l, bound ≤ l ∧ Siblings M.omega s.P.a s.L s.W v k.v l.v ∧
      ¬ OnShared (bookOf s h) d t v l := by
  obtain ⟨x,hx,no⟩ := priv
  have read := IU311Internal.tab_spec (1 : N M).v (V.const x)
  have word : Word (Alphabet s.P s.B s.C s.E d (rankIndex s.P v)) 1 (IU311Internal.unary M x) :=
    ⟨read.1,fun j hj => (read.2 j hj).symm ▸ hx⟩
  refine unbounded_of_scalar (bookOf s h) d v _ ?_ bound
  intro m
  obtain ⟨l,par,big,eq⟩ := put_plain s h pr k m _ word
  refine ⟨l,big,par,?_⟩
  intro on
  have valid := record_at_split s h va pr pre on
  rw [eq] at valid
  obtain ⟨_,n,w,_,_,hw,_,er⟩ := valid
  obtain ⟨len,ev⟩ := op_inj (op_inj (op_inj er).2).1
  have len' : (1 : N M) = n := N.ext len
  have ev' : IU311Internal.unary M x = w := ev
  subst w n
  have h₀ := IU4101BottomRecords.zero_in_one M
  exact no ((read.2 _ h₀) ▸ hw.2 _ h₀)

#print axioms same_past
#print axioms put_record
#print axioms successor_common_many
#print axioms successor_private_many
end IU4102PreparedSplit
