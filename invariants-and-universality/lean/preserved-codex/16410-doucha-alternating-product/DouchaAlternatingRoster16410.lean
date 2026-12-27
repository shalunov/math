import DouchaBaseImage16410
import DouchaMarkedProduct16410

/-! Produce genuine last-exterior marks for existing model-finite
alternating factor words. Input hypotheses contain no conclusion. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxRecDepth 8500

namespace IU16410.DouchaMixed
open ZFCModel SINMetric FreeWord
variable {M : ZFCModel.{0}}

private def LastOrBase (M : ZFCModel.{0}) (l B r : M.obj) : Prop :=
  SignedLettersIn M l r B ∨
    ∃ i a, M.mem i r ∧ M.atPair l i a ∧ ¬M.mem a B ∧
      ∀ j b, M.mem j r → M.mem i j → M.atPair l j b → M.mem b B

private theorem dLastOrBase (M : ZFCModel.{0}) (l B r : Nat) :
    M.D (fun s => LastOrBase M (s l) (s B) (s r)) := by
  unfold LastOrBase
  repeat first | apply dSignedLettersIn | apply ZFCModel.D.atom | apply ZFCModel.D.atPair |
    apply ZFCModel.D.either | apply ZFCModel.D.some | apply ZFCModel.D.both |
    apply ZFCModel.D.neg | apply ZFCModel.D.every | apply ZFCModel.D.imp

private theorem prev_in {i n : M.obj} (hn : M.mem n M.omega) (h : M.mem (M.succ i) (M.succ n)) :
    M.mem i n := by
  have self := (M.mem_succ i i).mpr (.inr rfl)
  rcases (M.mem_succ _ _).mp h with h|h
  · exact M.omega_ord.2.1 _ hn _ h _ self
  · exact h ▸ self

/-- A nonempty exterior part of a real internally finite graph
has a last occurrence, by induction in the model. -/
theorem last_exterior {B S n l : M.obj} (hn : M.mem n M.omega) (L : M.Map l n S)
    (notAll : ¬SignedLettersIn M l n B) :
    ∃ i a, ExteriorMark M B S n l i a := by
  classical
  have each : ∀ t, M.mem t M.omega → M.mem t (M.succ n) → LastOrBase M l B t := by
    refine M.induct (push l (push B (M.env (M.succ n))))
      (fun s => M.mem (s 0) (s 3) → LastOrBase M (s 1) (s 2) (s 0))
      ((ZFCModel.D.atom M 0 3).imp (dLastOrBase M 1 2 0)) ?_ ?_
    · intro _
      exact .inl (fun j _ h _ => (M.laws.empty_spec j h).elim)
    · intro j jω ih bound
      have jn := prev_in hn bound
      have jRead := (L.2 j jn).2
      by_cases h : M.mem (M.app l j) B
      · rcases ih ((M.mem_succ _ _).mpr (.inl jn)) with good|⟨i,a,hi,ia,no,last⟩
        · refine .inl (fun t b ht tb => ?_)
          rcases (M.mem_succ _ _).mp ht with lt|e
          · exact good t b lt tb
          · subst t
            exact (map_at L tb) ▸ h
        · refine .inr ⟨i,a,(M.mem_succ _ _).mpr (.inl hi),ia,no,fun t b ht it tb => ?_⟩
          rcases (M.mem_succ _ _).mp ht with lt|e
          · exact last t b lt it tb
          · subst t
            exact (map_at L tb) ▸ h
      · refine .inr ⟨j,_,(M.mem_succ _ _).mpr (.inr rfl),jRead,h,fun t _ ht jt _ => ?_⟩
        rcases (M.mem_succ _ _).mp ht with lt|e
        · exact (not_self M j (M.omega_ord.2.1 _ jω _ lt _ jt)).elim
        · exact (not_self M j (e ▸ jt)).elim
  rcases each n hn ((M.mem_succ _ _).mpr (.inr rfl)) with good|⟨i,a,hi,ia,no,tail⟩
  · exact (notAll good).elim
  · exact ⟨i,a,hi,ia,(pair_domain L ia).2,no,tail⟩

/-- Read the true exterior mark from a factor word outside the
actual base image. Its original word and letter graph stay unchanged. -/
theorem marked_factor_word {A C E f w : M.obj}
    (Base : SignedGroupChart M A) (Factor : SignedGroupChart M C) (U : SignedGroupChart M E)
    (ab : M.sub A E) (cb : M.sub C E) (emb : Embedding Base.group U.group f)
    (literal : ∀ w, M.mem w Base.group.carrier → M.app f w = w)
    (member : M.mem w Factor.group.carrier)
    (outside : ¬∃ b, M.mem b Base.group.carrier ∧ M.atPair f b w) :
    ∃ n l i a, w = M.ordered n l ∧ M.mem n M.omega ∧ M.Map l n Factor.letters ∧
      M.Map l n U.letters ∧ Reduced M U.opposite l ∧
        ExteriorMark M Base.letters Factor.letters n l i a := by
  have FC := (Factor.word_iff _).mp member
  have UC := signed_subword Factor.signed U.signed cb FC
  obtain ⟨n,l,rfl,hn,L,_⟩ := FC
  obtain ⟨_,L',red⟩ := code_read.mp UC
  have no : ¬SignedLettersIn M l n Base.letters :=
    fun all => outside ((signed_base_image_iff Base U ab emb literal hn L' red).mpr all)
  obtain ⟨i,a,h⟩ := last_exterior hn L no
  exact ⟨n,l,i,a,rfl,hn,L,L',red,h⟩

/-- Actual finite ambient-word and two-tag maps. The hypotheses say
only that the inputs alternate between factors and avoid the base. -/
structure AlternatingInput (M : ZFCModel.{0}) (A L R U incl n w c : M.obj) : Prop where
  words : M.Map w n U
  tags : M.Map c n M.two
  colours : ∀ i, M.mem i n →
    (M.app c i = M.empty ∧ M.mem (M.app w i) L) ∨
    (M.app c i = M.one ∧ M.mem (M.app w i) R)
  alternate : ∀ i, M.mem (M.succ i) n → M.app c i ≠ M.app c (M.succ i)
  outside : ∀ i, M.mem i n → ¬∃ y, M.mem y A ∧ M.atPair incl y (M.app w i)

def ColourMark (M : ZFCModel.{0}) (A L R z o n l k a c : M.obj) : Prop :=
  (c = z ∧ ExteriorMark M A L n l k a) ∨ (c = o ∧ ExteriorMark M A R n l k a)

theorem dColourMark (M : ZFCModel.{0}) (A L R z o n l k a c : Nat) :
    M.D (fun s => ColourMark M (s A) (s L) (s R) (s z) (s o) (s n) (s l) (s k) (s a) (s c)) := by
  unfold ColourMark
  repeat first | apply dExteriorMark | apply ZFCModel.D.either | apply ZFCModel.D.both |
    apply ZFCModel.D.equal

/-- The selected value consists only of an internal index and signed
letter, read with its literal word and existing factor tag. -/
def MarkedRosterRow (M : ZFCModel.{0}) (A L R z o w tags i q : M.obj) : Prop :=
  ∃ word c n l j a, M.atPair w i word ∧ M.atPair tags i c ∧ word = M.ordered n l ∧
    q = M.ordered j a ∧ ColourMark M A L R z o n l j a c

theorem dMarkedRosterRow (M : ZFCModel.{0}) (A L R z o w tags i q : Nat) :
    M.D (fun s => MarkedRosterRow M (s A) (s L) (s R) (s z) (s o)
      (s w) (s tags) (s i) (s q)) := by
  unfold MarkedRosterRow
  repeat first | apply dColourMark | apply ZFCModel.D.atPair | apply ZFCModel.D.orderedEq |
    apply ZFCModel.D.both | apply ZFCModel.D.some

/-- Build an actual total mark table inside the model, and the original
WordScan over exactly the same input word graph. -/
theorem build_marked_alternating_roster {A C D E f n w tags : M.obj}
    (Base : SignedGroupChart M A) (Left : SignedGroupChart M C) (Right : SignedGroupChart M D)
    (U : SignedGroupChart M E) (ab : M.sub A E) (cb : M.sub C E) (db : M.sub D E)
    (emb : Embedding Base.group U.group f)
    (literal : ∀ x, M.mem x Base.group.carrier → M.app f x = x)
    (hn : M.mem n M.omega)
    (I : AlternatingInput M Base.group.carrier Left.group.carrier Right.group.carrier U.group.carrier f n w tags) :
    ∃ Q marks scans, M.Product M.omega U.letters Q ∧ M.Map marks n Q ∧
      WordScan U.group w n scans ∧
      ∀ i, M.mem i n → MarkedRosterRow M Base.letters Left.letters Right.letters
        M.empty M.one w tags i (M.app marks i) := by
  obtain ⟨Q,QR⟩ := M.cartesian M.omega U.letters
  let env := push Base.letters (push Left.letters (push Right.letters (push M.empty
      (push M.one (push w (M.env tags))))))
  obtain ⟨r,RR⟩ := M.relate n Q env
    (fun s => MarkedRosterRow M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1))
    (dMarkedRosterRow M 5 6 7 8 9 10 11 0 1)
  change M.Rel n Q r (MarkedRosterRow M Base.letters Left.letters Right.letters M.empty M.one w tags) at RR
  obtain ⟨marks,P,read⟩ := select RR (fun i hi => by
    rcases I.colours i hi with ⟨zero,hin⟩|⟨one,hin⟩
    · obtain ⟨k,l,j,a,ev,kω,_,_,_,mark⟩ :=
        marked_factor_word Base Left U ab cb emb literal hin (I.outside i hi)
      have memQ := (QR (M.ordered j a)).mpr ⟨j,a,M.omega_ord.1 _ kω _ mark.index,
        Left.signed.subletters U.signed cb _ mark.factor,rfl⟩
      exact ⟨_,memQ,_,_,k,l,j,a,(I.words.2 i hi).2,(I.tags.2 i hi).2,ev,rfl,.inl ⟨zero,mark⟩⟩
    · obtain ⟨k,l,j,a,ev,kω,_,_,_,mark⟩ :=
        marked_factor_word Base Right U ab db emb literal hin (I.outside i hi)
      have memQ := (QR (M.ordered j a)).mpr ⟨j,a,M.omega_ord.1 _ kω _ mark.index,
        Right.signed.subletters U.signed db _ mark.factor,rfl⟩
      exact ⟨_,memQ,_,_,k,l,j,a,(I.words.2 i hi).2,(I.tags.2 i hi).2,ev,rfl,.inr ⟨one,mark⟩⟩)
  obtain ⟨s,S⟩ := word_scan_exists U.group hn I.words
  exact ⟨Q,marks,s,QR,P,S,read⟩

end IU16410.DouchaMixed
