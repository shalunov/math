import IU862NativeRationalOperations

/-! Positive rational interpolation for sum cuts. No external rational
numbers or arithmetic oracle enter the physical operations. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5900

local infixl:70 " *ₘ " => times
local infixl:65 " +ₘ " => plus

theorem add_cut_exact {a b : N M} (h : b ≤ a) : b +ₘ cut a b = a := by
  apply D.ind (r:=fun i => i ≤ a → i +ₘ cut a i = a) _ _ _ b h
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const a)).imp ((i.add ((Num.const a).cut i)).eq (Num.const a))
  · intro _
    simp [cut0]
  · intro i ih h
    have lt := Sle.mp h
    have nonzero : cut a i ≠ 0 := fun z => nlt ((cut_le a i).mp z) lt
    obtain ⟨r,e⟩ := (casesN (cut a i)).resolve_left nonzero
    have q := ih (.inr lt)
    rw [e,ps] at q
    rwa [cuts,e,pred_s,sp]

def qSub (a b : QPos M) (h : QLt b a) : QPos M :=
  ⟨cut (a.num *ₘ b.den) (b.num *ₘ a.den),a.den *ₘ b.den,
    by
      rcases zle (cut (a.num *ₘ b.den) (b.num *ₘ a.den)) with e|l
      · exact (nlt ((cut_le _ _).mp e.symm) h).elim
      · exact l,
    mul_pos a.den_pos b.den_pos⟩

theorem q_sub_add (a b : QPos M) (h : QLt b a) : QEq (qAdd (qSub a b h) b) a := by
  have e := add_cut_exact (.inr h : b.num *ₘ a.den ≤ a.num *ₘ b.den)
  have c : (qSub a b h).num +ₘ b.num *ₘ a.den = a.num *ₘ b.den := by
    simpa only [qSub,comm] using e
  change ((qSub a b h).num *ₘ b.den +ₘ b.num *ₘ (a.den *ₘ b.den)) *ₘ a.den =
    a.num *ₘ (a.den *ₘ b.den *ₘ b.den)
  have q : b.num *ₘ (a.den *ₘ b.den) = b.num *ₘ a.den *ₘ b.den := (mul_assoc _ _ _).symm
  rw [q,← add_mul,c]
  simp only [mul_left_comm,mul_comm]

def qHalf (a : QPos M) : QPos M :=
  ⟨a.num,plus a.den a.den,a.num_pos,add_pos_left a.den_pos⟩

theorem q_half_lt (a : QPos M) : QLt (qHalf a) a := by
  change a.num *ₘ a.den < a.num *ₘ (a.den +ₘ a.den)
  rw [mul_add]
  simpa only [p0] using strictR (a.num *ₘ a.den) (mul_pos a.num_pos a.den_pos)

/-- Below a positive sum, either the right summand already suffices
or the left summand can be strictly decreased. -/
theorem q_add_left_rounded {a b x : QPos M} (h : QLt x (qAdd a b)) :
    QLt x b ∨ ∃ r : QPos M, QLt r a ∧ QLt x (qAdd r b) := by
  rcases q_trichotomy x b with l|e|l
  · exact .inl l
  · exact .inr ⟨qHalf a,q_half_lt a,(qEq_lt_left e).mpr (q_lt_add_right _ _)⟩
  · let k := qSub x b l
    have e := q_sub_add x b l
    have klt := (q_add_lt_right b).mp ((qEq_lt_left e).mpr h)
    obtain ⟨r,kr,ra⟩ := q_dense klt
    exact .inr ⟨r,ra,(qEq_lt_left e).mp ((q_add_lt_right b).mpr kr)⟩

theorem q_add_right_rounded {a b x : QPos M} (h : QLt x (qAdd a b)) :
    QLt x a ∨ ∃ r : QPos M, QLt r b ∧ QLt x (qAdd a r) := by
  rcases q_add_left_rounded ((qEq_lt_right (q_add_comm a b)).mp h) with t|⟨r,g,t⟩
  · exact .inl t
  · exact .inr ⟨r,g,(qEq_lt_right (q_add_comm r a)).mp t⟩

theorem q_mul_left_rounded {a b x : QPos M} (h : QLt x (qMul a b)) :
    ∃ r : QPos M, QLt r a ∧ QLt x (qMul r b) := by
  obtain ⟨r,l,e⟩ := q_dense ((q_div_lt_iff (a:=x) (b:=b) (c:=a)).mpr h)
  exact ⟨r,e,(q_div_lt_iff (a:=x) (b:=b) (c:=r)).mp l⟩

theorem q_mul_right_rounded {a b x : QPos M} (h : QLt x (qMul a b)) :
    ∃ r : QPos M, QLt r b ∧ QLt x (qMul a r) := by
  obtain ⟨r,l,e⟩ := q_mul_left_rounded ((qEq_lt_right (q_mul_comm a b)).mp h)
  exact ⟨r,l,(qEq_lt_right (q_mul_comm r a)).mp e⟩

theorem cut_add_rational (a b : QPos M) :
    CutAdd M (RationalCut M a) (RationalCut M b) = RationalCut M (qAdd a b) := by
  have ma := rationalCut_mem a
  have mb := rationalCut_mem b
  apply numerical_cut_ext (cutAdd_mem ma mb) (rationalCut_mem _)
  intro x
  rw [cutAdd_has ma mb,rationalCut_has,rationalCut_has,rationalCut_has]
  constructor
  · rintro (h|h|⟨r,s,hr,hs,e⟩)
    · exact qLt_trans h (q_lt_add_left _ _)
    · exact qLt_trans h (q_lt_add_right _ _)
    · exact qLt_trans e (qLt_trans ((q_add_lt_right s).mpr ((rationalCut_has _ _).mp hr))
        ((q_add_lt_left a).mpr ((rationalCut_has _ _).mp hs)))
  · intro e
    rcases q_add_left_rounded e with c|⟨r,hr,g⟩
    · exact .inr (.inl c)
    rcases q_add_right_rounded g with c|⟨s,hs,w⟩
    · exact .inl (qLt_trans c hr)
    · exact .inr (.inr ⟨r,s,(rationalCut_has _ _).mpr hr,(rationalCut_has _ _).mpr hs,w⟩)

theorem cut_mul_rational (a b : QPos M) :
    CutMul M (RationalCut M a) (RationalCut M b) = RationalCut M (qMul a b) := by
  have ma := rationalCut_mem a
  have mb := rationalCut_mem b
  apply numerical_cut_ext (cutMul_mem ma mb) (rationalCut_mem _)
  intro x
  rw [cutMul_has ma mb,rationalCut_has]
  constructor
  · rintro ⟨r,s,hr,hs,w⟩
    exact qLt_trans w (qLt_trans ((q_mul_lt_right s).mpr ((rationalCut_has _ _).mp hr))
      ((q_mul_lt_left a).mpr ((rationalCut_has _ _).mp hs)))
  · intro h
    obtain ⟨r,ra,q⟩ := q_mul_left_rounded h
    obtain ⟨s,sb,p⟩ := q_mul_right_rounded q
    exact ⟨r,s,(rationalCut_has _ _).mpr ra,(rationalCut_has _ _).mpr sb,p⟩

end IU862.Native.Arithmetic
end
