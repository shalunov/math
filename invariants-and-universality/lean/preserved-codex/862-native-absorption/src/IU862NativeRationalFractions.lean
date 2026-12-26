import IU862NativeRationalNat

/-! Positive fractions over the physical model's omega. Fractions
are not externally quotiented; comparisons and all equalities use
cross multiplication on these precise rational word codes. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU862.Native.Arithmetic
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5800

local infixl:70 " *ₘ " => times
local infixl:65 " +ₘ " => plus

structure QPos (M : Model.{u}) where
  num : N M
  den : N M
  num_pos : 0 < num
  den_pos : 0 < den

def qOne (M : Model.{u}) : QPos M := ⟨1,1,next 0,next 0⟩

def QEq (a b : QPos M) := a.num *ₘ b.den = b.num *ₘ a.den
def QLt (a b : QPos M) := a.num *ₘ b.den < b.num *ₘ a.den

def qAdd (a b : QPos M) : QPos M :=
  ⟨a.num *ₘ b.den +ₘ b.num *ₘ a.den,a.den *ₘ b.den,
    add_pos_left (mul_pos a.num_pos b.den_pos),mul_pos a.den_pos b.den_pos⟩

def qMul (a b : QPos M) : QPos M :=
  ⟨a.num *ₘ b.num,a.den *ₘ b.den,mul_pos a.num_pos b.num_pos,mul_pos a.den_pos b.den_pos⟩

def qDiv (a b : QPos M) : QPos M :=
  ⟨a.num *ₘ b.den,a.den *ₘ b.num,mul_pos a.num_pos b.den_pos,mul_pos a.den_pos b.num_pos⟩

theorem qEq_refl (a : QPos M) : QEq a a := rfl

theorem qEq_symm {a b : QPos M} (h : QEq a b) : QEq b a := h.symm

theorem qLt_irrefl (a : QPos M) : ¬ QLt a a := ir _

theorem qLt_trans {a b c : QPos M} (e : QLt a b) (f : QLt b c) : QLt a c := by
  apply (mul_lt_cancel_right b.den_pos).mp
  have x := mul_strict_of_pos_right c.den_pos e
  have y := mul_strict_of_pos_right a.den_pos f
  have h : a.num *ₘ c.den *ₘ b.den < b.num *ₘ c.den *ₘ a.den := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using x
  exact IU823FO.trans h (by simpa only [mul_assoc,mul_left_comm,mul_comm] using y)

theorem qEq_lt_left {a b c : QPos M} (h : QEq a b) : QLt a c ↔ QLt b c := by
  unfold QEq at h
  unfold QLt
  have e : a.num *ₘ c.den *ₘ b.den = b.num *ₘ c.den *ₘ a.den := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using congrArg (fun n => n *ₘ c.den) h
  have f : c.num *ₘ a.den *ₘ b.den = c.num *ₘ b.den *ₘ a.den := by
    simp only [mul_left_comm,mul_comm]
  calc
    _ ↔ a.num *ₘ c.den *ₘ b.den < c.num *ₘ a.den *ₘ b.den :=
      (mul_lt_cancel_right b.den_pos).symm
    _ ↔ b.num *ₘ c.den *ₘ a.den < c.num *ₘ b.den *ₘ a.den := by rw [e,f]
    _ ↔ _ := mul_lt_cancel_right a.den_pos

theorem qEq_lt_right {a b c : QPos M} (h : QEq a b) : QLt c a ↔ QLt c b := by
  unfold QEq at h
  unfold QLt
  have e : a.num *ₘ c.den *ₘ b.den = b.num *ₘ c.den *ₘ a.den := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using congrArg (fun n => n *ₘ c.den) h
  have f : c.num *ₘ a.den *ₘ b.den = c.num *ₘ b.den *ₘ a.den := by
    simp only [mul_left_comm,mul_comm]
  calc
    _ ↔ c.num *ₘ a.den *ₘ b.den < a.num *ₘ c.den *ₘ b.den :=
      (mul_lt_cancel_right b.den_pos).symm
    _ ↔ c.num *ₘ b.den *ₘ a.den < b.num *ₘ c.den *ₘ a.den := by rw [e,f]
    _ ↔ _ := mul_lt_cancel_right a.den_pos

theorem qEq_trans {a b c : QPos M} (e : QEq a b) (f : QEq b c) : QEq a c := by
  apply mul_eq_cancel_right b.den_pos
  have x := congrArg (fun n => n *ₘ c.den) e
  have y := congrArg (fun n => n *ₘ a.den) f
  have h : a.num *ₘ c.den *ₘ b.den = b.num *ₘ c.den *ₘ a.den := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using x
  exact h.trans (by simpa only [QEq,mul_assoc,mul_left_comm,mul_comm] using y)

theorem q_trichotomy (a b : QPos M) : QLt a b ∨ QEq a b ∨ QLt b a := by
  rcases total (a.num *ₘ b.den) (b.num *ₘ a.den) with (h|h)|h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h)

theorem q_dense {a b : QPos M} (h : QLt a b) : ∃ c, QLt a c ∧ QLt c b := by
  let c : QPos M := ⟨a.num +ₘ b.num,a.den +ₘ b.den,add_pos_left a.num_pos,add_pos_left a.den_pos⟩
  refine ⟨c,?_,?_⟩
  · change a.num *ₘ (a.den +ₘ b.den) < (a.num +ₘ b.num) *ₘ a.den
    rw [mul_add,add_mul]
    exact strictR _ h
  · change (a.num +ₘ b.num) *ₘ b.den < b.num *ₘ (a.den +ₘ b.den)
    rw [add_mul,mul_add]
    exact add_strict_left _ h

theorem q_add_comm (a b : QPos M) : QEq (qAdd a b) (qAdd b a) := by
  simp only [QEq,qAdd,mul_left_comm,mul_comm,comm]

theorem q_add_assoc (a b c : QPos M) : QEq (qAdd (qAdd a b) c) (qAdd a (qAdd b c)) := by
  simp only [QEq,qAdd,mul_add,mul_left_comm,mul_comm,add_assoc,comm]

theorem q_mul_comm (a b : QPos M) : QEq (qMul a b) (qMul b a) := by
  simp only [QEq,qMul,mul_left_comm,mul_comm]

theorem q_mul_assoc (a b c : QPos M) : QEq (qMul (qMul a b) c) (qMul a (qMul b c)) := by
  simp only [QEq,qMul,mul_left_comm,mul_comm]

theorem q_mul_one (a : QPos M) : QEq (qMul a (qOne M)) a := by
  simp only [QEq,qMul,qOne,mul_one]

theorem q_mul_div_cancel (a b : QPos M) : QEq (qMul (qDiv a b) b) a := by
  simp only [QEq,qMul,qDiv,mul_left_comm,mul_comm]

theorem q_div_mul_cancel (a b : QPos M) : QEq (qDiv (qMul a b) b) a := by
  simp only [QEq,qMul,qDiv,mul_left_comm,mul_comm]

theorem q_mul_lt_right {a b : QPos M} (c : QPos M) :
    QLt (qMul a c) (qMul b c) ↔ QLt a b := by
  have e := mul_lt_cancel_right (a:=a.num *ₘ b.den) (b:=b.num *ₘ a.den)
      (mul_pos c.num_pos c.den_pos)
  simpa only [QLt,qMul,mul_assoc,mul_left_comm,mul_comm] using e

theorem q_mul_lt_left {a b : QPos M} (c : QPos M) :
    QLt (qMul c a) (qMul c b) ↔ QLt a b := by
  rw [qEq_lt_left (q_mul_comm c a),qEq_lt_right (q_mul_comm c b)]
  exact q_mul_lt_right c

theorem q_div_lt_iff {a b c : QPos M} : QLt (qDiv a b) c ↔ QLt a (qMul c b) := by
  rw [← q_mul_lt_right b (a:=qDiv a b) (b:=c),qEq_lt_left (q_mul_div_cancel a b)]

theorem q_lt_div_iff {a b c : QPos M} : QLt a (qDiv b c) ↔ QLt (qMul a c) b := by
  rw [← q_mul_lt_right c (a:=a) (b:=qDiv b c),qEq_lt_right (q_mul_div_cancel b c)]

theorem q_add_lt_right {a b : QPos M} (c : QPos M) :
    QLt (qAdd a c) (qAdd b c) ↔ QLt a b := by
  let f := c.den *ₘ c.den
  let s := c.num *ₘ (a.den *ₘ (b.den *ₘ c.den))
  have d : 0 < f := mul_pos c.den_pos c.den_pos
  have g : (a.num *ₘ c.den +ₘ c.num *ₘ a.den) *ₘ (b.den *ₘ c.den) =
      s +ₘ (a.num *ₘ b.den) *ₘ f := by
    rw [add_mul]
    simp only [s,f,comm,mul_left_comm,mul_comm]
  have k : (b.num *ₘ c.den +ₘ c.num *ₘ b.den) *ₘ (a.den *ₘ c.den) =
      s +ₘ (b.num *ₘ a.den) *ₘ f := by
    rw [add_mul]
    simp only [s,f,comm,mul_left_comm,mul_comm]
  unfold QLt
  change ((a.num *ₘ c.den +ₘ c.num *ₘ a.den) *ₘ (b.den *ₘ c.den) <
    (b.num *ₘ c.den +ₘ c.num *ₘ b.den) *ₘ (a.den *ₘ c.den)) ↔ _
  rw [g,k]
  constructor
  · intro lt
    apply (mul_lt_cancel_right d).mp
    apply (split_lt _ _).resolve_right
    rintro (e|l)
    · exact ir _ (by simpa only [e] using lt)
    · exact ir _ (IU823FO.trans (strictR _ l) lt)
  · intro lt
    exact strictR _ (mul_strict_of_pos_right d lt)

theorem q_add_lt_left {a b : QPos M} (c : QPos M) :
    QLt (qAdd c a) (qAdd c b) ↔ QLt a b := by
  rw [qEq_lt_left (q_add_comm c a),qEq_lt_right (q_add_comm c b)]
  exact q_add_lt_right c

theorem q_lt_add_left (a b : QPos M) : QLt a (qAdd a b) := by
  unfold QLt
  change a.num *ₘ (a.den *ₘ b.den) < (a.num *ₘ b.den +ₘ b.num *ₘ a.den) *ₘ a.den
  rw [add_mul]
  have e : a.num *ₘ (a.den *ₘ b.den) = a.num *ₘ b.den *ₘ a.den := by
    simp only [mul_left_comm,mul_comm]
  rw [e]
  simpa only [p0] using strictR (a.num *ₘ b.den *ₘ a.den) (mul_pos (mul_pos b.num_pos a.den_pos) a.den_pos)

theorem q_lt_add_right (a b : QPos M) : QLt b (qAdd a b) :=
  (qEq_lt_right (q_add_comm a b)).mpr (q_lt_add_left b a)

theorem q_mul_add (a b c : QPos M) : QEq (qMul a (qAdd b c)) (qAdd (qMul a b) (qMul a c)) := by
  simp only [QEq,qMul,qAdd,mul_add,comm,mul_left_comm,mul_comm]

end IU862.Native.Arithmetic
end
