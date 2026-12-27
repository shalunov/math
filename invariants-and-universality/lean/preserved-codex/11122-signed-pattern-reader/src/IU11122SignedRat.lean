import IU11122PatternReader

set_option maxHeartbeats 10000000
set_option maxRecDepth 3600
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

/- Signed rationals are an actual tagged pair in V. Empty tags include
zero. The other tag requires a strictly positive magnitude. -/
def plusQ (a b : N V) := V.ordered V.empty (frac a b)
def minusQ (a b : N V) := V.ordered V.one (frac a b)

def SignedQ (V : ZFCModel.{0}) (s : V.obj) :=
  ∃ a b : N V, 0 < b ∧ (s = plusQ a b ∨ (0 < a ∧ s = minusQ a b))

/-- The usual signed order by cases, independent of the normalization. -/
def SignedLT (V : ZFCModel.{0}) (s t : V.obj) :=
  ∃ q r, (s = V.ordered V.empty q ∧ t = V.ordered V.empty r ∧ RatLT V.toSets q r) ∨
    (s = V.ordered V.one q ∧ t = V.ordered V.empty r) ∨
    (s = V.ordered V.one q ∧ t = V.ordered V.one r ∧ RatLT V.toSets r q)

theorem tag_neq (V : ZFCModel.{0}) : V.empty ≠ V.one := (N.pos.mp (N.one_pos (V := V))).symm

theorem tag_pair (x y u v : V.obj) :
    V.ordered x y = V.ordered u v ↔ x = u ∧ y = v :=
  ⟨ordered_inj (M := V),fun ⟨a,b⟩ => a ▸ b ▸ rfl⟩

theorem lt_pp (hb : 0 < B) (hd : 0 < D) :
    SignedLT V (plusQ A B) (plusQ C D) ↔ A*D < C*B := by
  simp only [SignedLT, plusQ, tag_pair (V := V), tag_neq V, false_and, or_false,
    true_and]
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact (frac_lt hb hd).mp h
  · exact fun h => ⟨_,_,rfl,rfl,(frac_lt hb hd).mpr h⟩

theorem lt_mm (hb : 0 < B) (hd : 0 < D) :
    SignedLT V (minusQ A B) (minusQ C D) ↔ C*B < A*D := by
  simp only [SignedLT, minusQ, tag_pair (V := V), (tag_neq V).symm, false_and, false_or,
    and_false, true_and]
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact (frac_lt hd hb).mp h
  · exact fun h => ⟨_,_,rfl,rfl,(frac_lt hd hb).mpr h⟩

theorem lt_mp (a b c d : N V) : SignedLT V (minusQ a b) (plusQ c d) :=
  ⟨_,_,.inr (.inl ⟨rfl,rfl⟩)⟩

theorem not_lt_pm (a b c d : N V) : ¬ SignedLT V (plusQ a b) (minusQ c d) := by
  simp [SignedLT,plusQ,minusQ,tag_pair (V := V),tag_neq V,(tag_neq V).symm]

/-- A genuine nonempty proper rounded lower cut of all signed rationals. -/
def SignedCut (V : ZFCModel.{0}) (x : V.obj) :=
  (∃ s, V.mem s x) ∧ (∃ t, SignedQ V t ∧ ¬ V.mem t x) ∧
  (∀ s, V.mem s x → SignedQ V s ∧ ∃ t, V.mem t x ∧ SignedLT V s t) ∧
  ∀ s t, SignedQ V s → V.mem t x → SignedLT V s t → V.mem s x

theorem sign_plus (a : N V) (hb : 0 < B) : SignedQ V (plusQ a B) :=
  ⟨_,_,hb,.inl rfl⟩

theorem sign_minus (ha : 0 < A) (hb : 0 < B) : SignedQ V (minusQ A B) :=
  ⟨_,_,hb,.inr ⟨ha,rfl⟩⟩

/-- High and low are (b+2a)/(2(b+a)) and b/(2(b+a)). -/
def denomQ (a b : N V) := (b+a)+(b+a)
def highQ (a b : N V) := frac (b+a+a) (denomQ a b)
def lowQ (a b : N V) := frac b (denomQ a b)

def Interior (V : ZFCModel.{0}) (q : V.obj) :=
  PosRat V.toSets q ∧ RatLT V.toSets q (frac 1 1)

theorem pos_den (a : N V) (hb : 0 < B) : 0 < denomQ a B :=
  double_pos (add_pos_of_pos_of_nonneg hb (N.nonneg a))

theorem inside_frac (hb : 0 < B) : Interior V (frac A B) ↔ 0 < A ∧ A < B := by
  simp only [Interior,frac_lt hb N.one_pos, mul_one,one_mul]
  exact and_congr ⟨frac_pos_left,fun h => positive h hb⟩ Iff.rfl

theorem high_in (a : N V) (hb : 0 < B) : Interior V (highQ a B) := by
  apply (inside_frac (pos_den a hb)).mpr
  exact ⟨add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hb (N.nonneg a)) (N.nonneg a),
    plus_strict (by rw [add_comm B a]; exact plus_incr a hb) _⟩

theorem low_in (a : N V) (hb : 0 < B) : Interior V (lowQ a B) := by
  have pos := add_pos_of_pos_of_nonneg hb (N.nonneg a)
  exact (inside_frac (pos_den a hb)).mpr ⟨hb,
    (le_add_of_nonneg_right (N.nonneg a)).trans_lt (plus_incr _ pos)⟩

end
end IU11122
