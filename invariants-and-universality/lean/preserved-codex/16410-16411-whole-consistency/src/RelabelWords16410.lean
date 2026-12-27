import PrefixRoster16410

/-! Functorial relabeling of the actual signed-word charts. In particular
a generator retraction yields an actual split monomorphism on words. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
namespace IU16410.DouchaMixed
open FreeWord ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {A B i t x y f h : M.obj}

def LetterWord (M : ZFCModel.{0}) (i t x : M.obj) : Prop :=
  ∃ l a, x = M.ordered M.one l ∧ a = M.ordered i t ∧ M.atPair l M.empty a

theorem letter_exists (T : SignedGroupChart M A) (hi : M.mem i A) (ht : M.mem t M.two) :
    ∃ x, M.mem x T.group.carrier ∧ LetterWord M i t x := by
  have m : M.mem (M.ordered i t) T.letters := (T.signed.letters _).mpr ⟨_,_,hi,ht,rfl⟩
  obtain ⟨l,_,tip,c⟩ := singleton_word (opp := T.opposite) m
  exact ⟨_,(T.word_iff _).mpr c,l,_,rfl,rfl,tip⟩

theorem letter_unique (T : SignedGroupChart M A) (hx : M.mem x T.group.carrier) (hy : M.mem y T.group.carrier)
    (u : LetterWord M i t x) (v : LetterWord M i t y) : x = y := by
  obtain ⟨l,_,rfl,rfl,lp⟩ := u
  obtain ⟨r,_,rfl,rfl,rp⟩ := v
  have L := (code_read.mp ((T.word_iff _).mp hx)).2.1
  have R := (code_read.mp ((T.word_iff _).mp hy)).2.1
  apply congrArg (M.ordered M.one)
  apply M.map_ext L R
  intro j hj
  have e := ((M.mem_succ _ _).mp hj).resolve_left (M.laws.empty_spec j)
  rw [e,map_at L lp,map_at R rp]

theorem negative_letter (T : SignedGroupChart M A) (hi : M.mem i A)
    (hx : M.mem x T.group.carrier) (hy : M.mem y T.group.carrier)
    (u : LetterWord M i M.empty x) (v : LetterWord M i M.one y) :
    y = T.group.inverse x := by
  obtain ⟨l,_,rfl,rfl,lp⟩ := u
  obtain ⟨r,_,rfl,rfl,rp⟩ := v
  have L := (code_read.mp ((T.word_iff _).mp hx)).2.1
  have R := (code_read.mp ((T.word_iff _).mp hy)).2.1
  have hr := (T.signed.negZero _ hi).symm
  have inverse := (singleton_inverse_pair T.signed T.word_iff T.product
    (pair_domain L lp).2 L R lp (hr ▸ rp)).1
  have val : T.group.prod (M.ordered M.one l) (M.ordered M.one r) = T.group.id := inverse.trans T.identity.symm
  have ae := word_cancel_left T.group hx hy
  rw [val] at ae
  exact ae.symm.trans (T.group.unit_law _ (inverse_mem T.group hx)).2

theorem zero_tag (M : ZFCModel.{0}) : M.mem M.empty M.two :=
  (M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl)))

def Renames (T : SignedGroupChart M A) (V : SignedGroupChart M B) (f h : M.obj) : Prop :=
  M.Map f A B ∧ Hom T.group V.group h ∧ ∀ i t x, M.mem i A → M.mem t M.two →
    M.mem x T.group.carrier → LetterWord M i t x → LetterWord M (M.app f i) t (M.app h x)

theorem rename_words (T : SignedGroupChart M A) (V : SignedGroupChart M B) (F : M.Map f A B) :
    ∃ h, Renames T V f h := by
  obtain ⟨R,r⟩ := M.relate A V.group.carrier (push f (push M.one (M.env M.empty)))
    (fun s => ∃ j, M.atPair (s 2) (s 0) j ∧ ∃ l a, (s 1) = M.ordered (s 3) l ∧
      a = M.ordered j (s 4) ∧ M.atPair l (s 4) a) (by sets16410)
  change M.Rel A V.group.carrier R (fun i y =>
    ∃ j, M.atPair f i j ∧ LetterWord M j M.empty y) at r
  obtain ⟨α,H,read⟩ := select r (fun i hi => by
    obtain ⟨x,hx,hit⟩ := letter_exists V (F.2 _ hi).1 (zero_tag M)
    exact ⟨x,hx,_,(F.2 _ hi).2,hit⟩)
  obtain ⟨h,P,hit⟩ := signed_generator_hom (G := V.group) T H
  have pos (i x) (hi : M.mem i A) (hx : M.mem x T.group.carrier) (ax : LetterWord M i M.empty x) :
      LetterWord M (M.app f i) M.empty (M.app h x) := by
    obtain ⟨l,_,rfl,rfl,lp⟩ := ax
    obtain ⟨_,a,b⟩ := read _ hi
    rw [hit i l hi (code_read.mp ((T.word_iff _).mp hx)).2.1 lp,map_at F a]
    exact b
  refine ⟨h,F,P,?_⟩
  intro i t x hi ht hx ax
  rcases two_signs ht with rfl|rfl
  · exact pos _ _ hi hx ax
  obtain ⟨z,hz,az⟩ := letter_exists T hi (zero_tag M)
  obtain ⟨y,hy,ay⟩ := letter_exists V (F.2 _ hi).1 ht
  have inv := negative_letter V (F.2 _ hi).1 (P.1.2 _ hz).1 hy (pos _ _ hi hz az) ay
  rw [negative_letter T hi hz hx az ax,CentralPool.hom_preserves_inverse P hz,← inv]
  exact ay

theorem rename_retract {g u : M.obj} {T : SignedGroupChart M A} {V : SignedGroupChart M B}
    (P : Renames T V f h) (Q : Renames V T g u)
    (left : ∀ i, M.mem i A → M.app g (M.app f i) = i) :
    ∀ w, M.mem w T.group.carrier → M.app u (M.app h w) = w := by
  obtain ⟨X,r⟩ := M.cut T.group.carrier (push h (M.env u))
    (fun s => ∃ y, M.atPair (s 1) (s 0) y ∧ M.atPair (s 2) y (s 0)) (by sets16410)
  change ∀ w, M.mem w X ↔ M.mem w T.group.carrier ∧ ∃ y, M.atPair h w y ∧ M.atPair u y w at r
  have read (w) (hw : M.mem w T.group.carrier) : M.mem w X ↔ M.app u (M.app h w) = w := by
    rw [r]
    constructor
    · rintro ⟨_,_,a,b⟩
      rw [map_at P.2.1.1 a,map_at Q.2.1.1 b]
    intro e
    exact ⟨hw,_,(P.2.1.1.2 _ hw).2,(congrArg (M.atPair u (M.app h w)) e).mp (Q.2.1.1.2 _ (P.2.1.1.2 _ hw).1).2⟩
  have all : M.sub T.group.carrier X := by
    refine signed_closure T ((read _ T.group.unit_mem).mpr ?_) ?_
    · rw [P.2.1.2.1,Q.2.1.2.1]
    intro w a l hw ih ha L tip
    obtain ⟨i,t,hi,ht,rfl⟩ := (T.signed.letters _).mp ha
    have letter := letter_code T L
    have c : LetterWord M i t (M.ordered M.one l) := ⟨_,_,rfl,rfl,tip⟩
    have k := (P.2.1.1.2 _ letter).1
    have result := Q.2.2 _ _ _ (P.1.2 _ hi).1 ht k (P.2.2 _ _ _ hi ht letter c)
    rw [left _ hi] at result
    have fixed := letter_unique T (Q.2.1.1.2 _ k).1 letter result c
    apply (read _ (product_mem T.group hw letter)).mpr
    rw [P.2.1.2.2 _ _ hw letter,Q.2.1.2.2 _ _ (P.2.1.1.2 _ hw).1 k,(read _ hw).mp ih,fixed]
  exact fun w hw => (read _ hw).mp (all w hw)
end IU16410.DouchaMixed
