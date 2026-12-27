import IU11122IntervalSlack

set_option maxHeartbeats 9000000
set_option maxRecDepth 3600
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j x b μ d S c F ν p q r s t i e : V.obj}
variable {A B U K H E G T : V.obj} {a h D : N V}

/-- The interval belongs to the domain of the actual price map.
Every member of the cut is strictly below its excluded upper
threshold. Every negative threshold lies below its lower one. -/
theorem interval_in_unit_segment (P : BinaryPushforward V j x b μ d S c F ν)
    (seg : UnitSegment V S U) (pD : 0 < D) (top : a+h ≤ D)
    (ha : ∀ y, V.mem y A ↔ V.mem y S ∧ V.mem (plusQ a D) y ∧ ¬ V.mem (plusQ (a+h) D) y) :
    V.sub A U := by
  intro y my
  obtain ⟨sy,lo,hi⟩ := (ha y).mp my
  have cut := (P.eval.signed y).mp sy
  refine (seg y).mpr ⟨sy,?_,?_⟩
  · intro p hp
    have lt : LessQ V p (plusQ a D) :=
      lessQ_mono N.one_pos pD (by rw [zero_mul,mul_one]; exact N.nonneg _) hp
    exact cut.2.2.2 _ _ (lessQ_iff.mp lt).1 lo (lessQ_iff.mp lt).2.2
  intro p mp
  have lt : LessQ V p (plusQ (a+h) D) := lessQ_iff.mpr
    ⟨(cut.2.2.1 _ mp).1,sign_plus _ pD,signed_cross cut mp (sign_plus _ pD) hi⟩
  exact lessQ_mono pD N.one_pos (by rw [mul_one,one_mul]; exact top) lt

/-- The excluded threshold itself witnesses the strict upper test
for a wider open interval. This works also when a+h equals a. -/
theorem interval_open_code (book : OpenBook V S c K H) (pD : 0 < D)
    (ha : ∀ y, V.mem y A ↔ V.mem y S ∧ V.mem (plusQ a D) y ∧ ¬ V.mem (plusQ (a+h) D) y)
    {R M : N V} (pM : 0 < M) (wider : (a+h)*M < R*D) :
    ∃ i, V.mem i K ∧ V.sub A (V.app H i) ∧
      ∀ y, V.mem y (V.app H i) ↔ V.mem y S ∧ OpenTest V (plusQ a D) (plusQ R M) y := by
  have le : a ≤ a+h := le_add_of_nonneg_right (N.nonneg h)
  have lt : LessQ V (plusQ a D) (plusQ R M) :=
    (lessQ_pp pD pM).mpr ((mul_le_mul_of_nonneg_right le pM.le).trans_lt wider)
  have mi := pair_mem_open book.1 lt
  have dec := decode_pair_iff.mp (book.2.2 _ mi)
  refine ⟨_,mi,?_,dec⟩
  intro y my
  obtain ⟨sy,lo,hi⟩ := (ha y).mp my
  exact (dec y).mpr ⟨sy,lo,_,(lessQ_pp pD pM).mpr wider,hi⟩

/-- Compare the decoded open interval with a half-open event on
another mesh. Equality at the left endpoint is by cross multiplication. -/
theorem open_in_wider_interval (P : BinaryPushforward V j x b μ d S c F ν)
    {L W M : N V} (pD : 0 < D) (pM : 0 < M) (left : a*M = L*D)
    (dec : ∀ y, V.mem y e ↔ V.mem y S ∧ OpenTest V (plusQ a D) (plusQ (L+W) M) y)
    (hb : ∀ y, V.mem y B ↔ V.mem y S ∧ V.mem (plusQ L M) y ∧ ¬ V.mem (plusQ (L+W) M) y) :
    V.sub e B := by
  intro y my
  obtain ⟨sy,lo,w,lt,no⟩ := (dec y).mp my
  have cut := (P.eval.signed y).mp sy
  obtain ⟨sw,_,l⟩ := lessQ_iff.mp lt
  exact (hb y).mpr ⟨sy,(duplicate_plus cut pD pM left).mp lo,
    fun m => no (cut.2.2.2 _ _ sw m l)⟩

end
end IU11122
