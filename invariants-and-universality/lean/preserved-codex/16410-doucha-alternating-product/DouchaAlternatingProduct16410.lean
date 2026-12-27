import DouchaAlternatingRoster16410

/-! A model-finite alternating product of actual factor words outside
their exact base image stays outside that image. This is the concrete
signed-word case, not an amalgam or a metric theorem. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option maxRecDepth 9000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric FreeWord
variable {M : ZFCModel.{0}}

/-- A previous read of the product record and the matching literal
tag of its last input. This is an internal formula on both graphs. -/
def PrefixExterior (M : ZFCModel.{0}) (A L R z o tags p i : M.obj) : Prop :=
  ∃ j u word n l k a, i = M.succ j ∧ M.atPair tags j u ∧ M.atPair p i word ∧
    word = M.ordered n l ∧ ColourMark M A L R z o n l k a u

theorem dPrefixExterior (M : ZFCModel.{0}) (A L R z o tags p i : Nat) :
    M.D (fun s => PrefixExterior M (s A) (s L) (s R) (s z) (s o) (s tags) (s p) (s i)) := by
  unfold PrefixExterior
  repeat first | apply dColourMark | apply ZFCModel.D.succEq | apply ZFCModel.D.atPair |
    apply ZFCModel.D.orderedEq | apply ZFCModel.D.both | apply ZFCModel.D.some

private theorem prev_in {i n : M.obj} (hn : M.mem n M.omega) (h : M.mem (M.succ i) (M.succ n)) :
    M.mem i n := by
  have self := (M.mem_succ i i).mpr (.inr rfl)
  rcases (M.mem_succ _ _).mp h with h|h
  · exact M.omega_ord.2.1 _ hn _ h _ self
  · exact h ▸ self

private theorem tag_left {A L R U f n w tags i : M.obj}
    (I : AlternatingInput M A L R U f n w tags) (hi : M.mem i n)
    (e : M.app tags i = M.empty) : M.mem (M.app w i) L := by
  rcases I.colours i hi with ⟨_,h⟩|⟨h,_⟩
  · exact h
  · exact (M.succ_ne M.empty (h.symm.trans e)).elim

private theorem tag_right {A L R U f n w tags i : M.obj}
    (I : AlternatingInput M A L R U f n w tags) (hi : M.mem i n)
    (e : M.app tags i = M.one) : M.mem (M.app w i) R := by
  rcases I.colours i hi with ⟨h,_⟩|⟨_,h⟩
  · exact (M.succ_ne M.empty (e.symm.trans h)).elim
  · exact h

/-- The literal product scan preserves the last factor's exterior mark
at each model-internal nonempty prefix. The selected mark table is bound
by the original word and tag graph readbacks. -/
theorem alternating_prefix_exterior {A C D E f n w tags marks scan : M.obj}
    (Base : SignedGroupChart M A) (Left : SignedGroupChart M C) (Right : SignedGroupChart M D)
    (U : SignedGroupChart M E) (ab : M.sub A E) (cb : M.sub C E) (db : M.sub D E)
    (exactBase : ∀ x, M.mem x C → M.mem x D → M.mem x A)
    (hn : M.mem n M.omega)
    (I : AlternatingInput M Base.group.carrier Left.group.carrier Right.group.carrier U.group.carrier f n w tags)
    (S : WordScan U.group w n scan)
    (read : ∀ i, M.mem i n → MarkedRosterRow M Base.letters Left.letters Right.letters
        M.empty M.one w tags i (M.app marks i)) :
    ∀ i, M.mem i (M.succ n) → i ≠ M.empty →
      PrefixExterior M Base.letters Left.letters Right.letters M.empty M.one tags scan i := by
  let env := push Base.letters (push Left.letters (push Right.letters (push M.empty
      (push M.one (push tags (push scan (M.env (M.succ n))))))))
  have all : ∀ i, M.mem i M.omega → M.mem i (M.succ n) →
      i = M.empty ∨ PrefixExterior M Base.letters Left.letters Right.letters M.empty M.one tags scan i := by
    refine M.induct env
      (fun s => M.mem (s 0) (s 8) → s 0 = s 4 ∨
        PrefixExterior M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0))
      ((ZFCModel.D.atom M 0 8).imp ((ZFCModel.D.equal M 0 4).either (dPrefixExterior M 1 2 3 4 5 6 7 0)))
      (fun _ => .inl rfl) ?_
    intro i _ ih bound
    change M.mem (M.succ i) (M.succ n) at bound
    apply Or.inr
    change PrefixExterior M Base.letters Left.letters Right.letters M.empty M.one tags scan (M.succ i)
    have hi := prev_in hn bound
    have iS := (M.mem_succ _ _).mpr (.inl hi)
    change M.mem i (M.succ n) → i = M.empty ∨
      PrefixExterior M Base.letters Left.letters Right.letters M.empty M.one tags scan i at ih
    obtain ⟨word,c,k,g,j,a,wr,cr,we,_,current⟩ := read i hi
    have wordEq : M.app w i = M.ordered k g := (map_at I.words wr).trans we
    have tagEq : M.app tags i = c := map_at I.tags cr
    have curCode := (U.word_iff _).mp (wordEq ▸ (I.words.2 i hi).1)
    obtain ⟨kω,_,redCur⟩ := code_read.mp curCode
    rcases ih iS with iz|⟨prev,oldColour,z,m,l,oldI,oldA,prevEq,prevTag,oldRead,oldEq,last⟩
    · have outEq : M.app scan (M.succ i) = M.ordered k g := by
        have ini : M.app scan i = U.group.id := by rw [iz,S.start]
        rw [S.step i hi,ini]
        exact ((U.group.unit_law _ (I.words.2 _ hi).1).1).trans wordEq
      exact ⟨i,c,_,k,g,j,a,rfl,cr,outEq ▸ (S.map.2 _ bound).2,rfl,current⟩
    · have fixed : M.app scan i = M.ordered m l := (map_at S.map oldRead).trans oldEq
      have oldCode := (U.word_iff _).mp (fixed ▸ (S.map.2 i iS).1)
      obtain ⟨mω,L,redLeft⟩ := code_read.mp oldCode
      have different : oldColour ≠ c := by
        intro same
        have gap := I.alternate prev (prevEq ▸ hi)
        exact gap ((map_at I.tags prevTag).trans (same.trans
          (tagEq.symm.trans (congrArg (M.app tags) prevEq))))
      have prodEq : M.app scan (M.succ i) =
          U.group.prod (M.ordered m l) (M.ordered k g) := by
        rw [S.step i hi,fixed,wordEq]
      rcases last with ⟨oldZ,left⟩|⟨oldO,right⟩ <;>
        rcases current with ⟨nowZ,newLeft⟩|⟨nowO,newRight⟩
      · exact (different (oldZ.trans nowZ.symm)).elim
      · have inR := tag_right I hi (tagEq.trans nowO)
        have R := (code_read.mp ((Right.word_iff _).mp (wordEq ▸ inR))).2.1
        obtain ⟨t,out,b,_,_,_,prod,_,_,mark⟩ :=
          marked_two_word_product Base Left Right U ab cb db exactBase mω kω L R redLeft redCur left newRight
        exact ⟨i,c,_,t,out,b,a,rfl,cr,(prodEq.trans prod) ▸ (S.map.2 _ bound).2,rfl,.inr ⟨nowO,mark⟩⟩
      · have inL := tag_left I hi (tagEq.trans nowZ)
        have R := (code_read.mp ((Left.word_iff _).mp (wordEq ▸ inL))).2.1
        obtain ⟨t,out,b,_,_,_,prod,_,_,mark⟩ :=
          marked_two_word_product Base Right Left U ab db cb (fun x hD hC => exactBase x hC hD)
            mω kω L R redLeft redCur right newLeft
        exact ⟨i,c,_,t,out,b,a,rfl,cr,(prodEq.trans prod) ▸ (S.map.2 _ bound).2,rfl,.inl ⟨nowZ,mark⟩⟩
      · exact (different (oldO.trans nowO.symm)).elim
  intro i hi nz
  rcases all i (M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ hi) hi with h|h
  · exact (nz h).elim
  · exact h

/-- From an unmarked list with actual tags and original exterior
hypotheses, derive the existence of its actual WordValue outside the
base. Neither the input marks nor nonidentity are supplied. -/
theorem alternating_product_outside_base {A C D E f n w tags : M.obj}
    (Base : SignedGroupChart M A) (Left : SignedGroupChart M C) (Right : SignedGroupChart M D)
    (U : SignedGroupChart M E) (ab : M.sub A E) (cb : M.sub C E) (db : M.sub D E)
    (exactBase : ∀ x, M.mem x C → M.mem x D → M.mem x A)
    (emb : Embedding Base.group U.group f)
    (literal : ∀ x, M.mem x Base.group.carrier → M.app f x = x)
    (hn : M.mem n M.omega) (nz : n ≠ M.empty)
    (I : AlternatingInput M Base.group.carrier Left.group.carrier Right.group.carrier U.group.carrier f n w tags) :
    ∃ product, WordValue U.group w n product ∧ product ≠ U.group.id ∧
      ¬∃ b, M.mem b Base.group.carrier ∧ M.atPair f b product := by
  obtain ⟨_,marks,p,_,_,P,R⟩ :=
    build_marked_alternating_roster Base Left Right U ab cb db emb literal hn I
  have nP := (M.mem_succ n n).mpr (.inr rfl)
  obtain ⟨_,_,_,len,l,i,a,_,_,pRead,wordEq,colour⟩ :=
    alternating_prefix_exterior Base Left Right U ab cb db exactBase hn I P (marks := marks) R n nP nz
  have eq : M.app p n = M.ordered len l := (map_at P.map pRead).trans wordEq
  have code := (U.word_iff _).mp (eq ▸ (P.map.2 n nP).1)
  obtain ⟨lenω,L,red⟩ := code_read.mp code
  have exhibit : M.mem i len ∧ M.atPair l i a ∧ ¬M.mem a Base.letters := by
    rcases colour with ⟨_,m⟩|⟨_,m⟩ <;> exact ⟨m.index,m.read,m.exterior⟩
  refine ⟨M.app p n,⟨p,P,(P.map.2 _ nP).2⟩,fun isId => ?_,fun inBase => ?_⟩
  · have e := (ordered_inj (eq.symm.trans (isId.trans U.identity))).1
    exact M.laws.empty_spec _ (e ▸ exhibit.1)
  · have all := (signed_base_image_iff Base U ab emb literal lenω L red).mp (eq ▸ inBase)
    exact exhibit.2.2 (all i a exhibit.1 exhibit.2.1)

end IU16410.DouchaMixed
