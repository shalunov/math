import E2Power
import E2Worked

/-! A concrete finite dyadic trace. Its second entry is evaluated at its
own updated angle and history, not those from the frozen generic path. -/
noncomputable section
namespace ToralAbC.Nested.Budget.Power
open Plan

def startPhase : Phase Bits 0 := ⟨start, base, [],fun _ => Lift.one⟩
variable (P : Plan) (e : Tolerances)

def firstMove : Move startPhase :=
  Instruction.move startPhase P.entry₀.instruction e
theorem divFirst : ∃ j : ℕ, (firstMove P e).divisor.val = 2^j := ⟨0,rfl⟩
def l₀ := (firstMove P e).dyadic e (divFirst P e)
def one := (firstMove P e).nextPhase (l₀ P e)
theorem rows : (one P e).s.val = P.oldRows := P.d₀_eq

def second : Words Bits 1 (one P e).a (one P e).s :=
  P.entry₁ (one P e).a (one P e).s (rows P e) (one P e).past
def nextMove := Instruction.move (one P e) (second P e).instruction e
theorem divNext : ∃ j : ℕ, (nextMove P e).divisor.val = 2^j := ⟨0,rfl⟩
def l₁ := (nextMove P e).dyadic e (divNext P e)
def two := (nextMove P e).nextPhase (l₁ P e)

theorem growth :
    4*P.R₂^2+2 ≤ (l₀ P e).val ∧
    max (4*P.R₃^2) (9*(l₀ P e).val^2)+2 ≤ (l₁ P e).val :=
  ⟨((firstMove P e).dyadic_spec e (divFirst P e)).2.1,
   ((nextMove P e).dyadic_spec e (divNext P e)).2.1⟩

def A₀ := exponent (windowExponent 0) 5 chosen.first.M chosen.first.N
def A₁ :=
  let S := chosen.S (one chosen e).a
  exponent (windowExponent 1) secondV S.M S.N

theorem first_cert :
    Certificate 0 (oldExponent 5) A₀ startPhase.s.val (firstMove chosen e).c.val :=
  size_cert chosen.first (u := windowExponent 0) (v := 5) rfl rfl rfl rfl

theorem next_cert : Certificate 1 (oldExponent secondV) (A₁ e)
    (one chosen e).s.val (nextMove chosen e).c.val :=
  size_cert (chosen.S (one chosen e).a) (u := windowExponent 1) (v := secondV)
    rfl rfl (rows chosen e) rfl

theorem traced : Trace e (two chosen e) :=
  Trace.advance (Trace.advance (Trace.start startPhase rfl) (firstMove chosen e)
    (first_cert e) (divFirst chosen e)) (nextMove chosen e) (next_cert e) (divNext chosen e)

def Law :=
  let U := one chosen e
  let V := two chosen e
  let m := firstMove chosen e
  let m' := nextMove chosen e
  let s := l₀ chosen e
  let t := l₁ chosen e
  m.PowerChoice e s ∧ m'.PowerChoice e t ∧
  (4*chosen.R₂^2+2 ≤ s.val ∧ max (4*chosen.R₃^2) (9*s.val^2)+2 ≤ t.val) ∧
  MoveLaw m (oldExponent 5) A₀ ∧ MoveLaw m' (oldExponent secondV) (A₁ e) ∧
  (∀ w, chosen.entry₀.instruction.Implements e w (m.h w)) ∧
  (∀ w, (second chosen e).instruction.Implements e w (m'.h w)) ∧
  (∀ x, Both (e.K 0) (e.d 0) (startPhase.stage x) (U.stage x) ∧
        Both (e.K 1) (e.d 1) (U.stage x) (V.stage x)) ∧
  U.a.q = m.k.val*s.val*startPhase.a.q*startPhase.a.q ∧
  V.a.q = m'.k.val*t.val*U.a.q*U.a.q ∧
  ∀ d : ℕ, d.Prime → d ≠ 2 → (d ∣ V.a.q ↔ d = Scale.p 1 ∨ d = Scale.p 2)

theorem law : Law e := by
  have h := (firstMove chosen e).dyadic_spec e (divFirst chosen e)
  have h' := (nextMove chosen e).dyadic_spec e (divNext chosen e)
  refine ⟨h,h',growth chosen e,move_law _ (first_cert e),move_law _ (next_cert e),
    fun w => (chosen.entry₀.instruction.realize e w).choose_spec,
    fun w => ((second chosen e).instruction.realize e w).choose_spec,
    fun x => ⟨h.2.2.2.2 x,h'.2.2.2.2 x⟩,rfl,rfl,?_⟩
  intro d hd ho
  apply (trace_support (traced e) hd ho).trans
  constructor
  · rintro ⟨i,hi,rfl⟩
    interval_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h₀|h₁)
    · exact ⟨0,by decide,h₀⟩
    · exact ⟨1,by decide,h₁⟩

end ToralAbC.Nested.Budget.Power
