module
public import PrincipalUnary14
public import Terms13
@[expose] public section
noncomputable section
open Set Complex
namespace EAC.ResultI.Count.HP.Local.Real14
open EAC.ResultI.Count.HP.Uniform

def logGraph (f : ℝ→ℝ) := ∀ {α : Type} {U : Set (α→ℂ)} {t y : α→ℝ},
    T true U t → T true U y → Form true U (fun a => f (t a) = y a)

/-- Real exponential already lives in the literal EAC principal-log language. -/
theorem exponential_in_log : logGraph Real.exp := by
  intro α U t y ht hy
  apply ((lt (c 0) hy).conj (Form.eq (Expr.log rfl hy) ht)).congr
  intro a
  constructor
  · rintro ⟨h,e⟩
    rw [←Complex.ofReal_log h.le,Complex.ofReal_inj] at e
    rw [←e,Real.exp_log h]
  rintro e
  change 0<y a ∧ Complex.log (y a:ℂ) = (t a:ℂ)
  rw [←e,←Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]
  exact ⟨Real.exp_pos _,rfl⟩

def angle (t : ℝ) : ℂ := ((Real.pi*t/2 : ℝ):ℂ)*I
def trigger (t : ℝ) (z : ℂ) := z≠0 ∧ z.log = angle t

theorem trigger_iff {t : ℝ} (ht : |t|≤1) (z : ℂ) : trigger t z ↔ z=Complex.exp (angle t) := by
  have ha : (angle t).im = Real.pi*t/2 := by simp [angle]
  have hT := abs_le.mp ht
  have hπ := Real.pi_pos
  have lo : -Real.pi < (angle t).im := by rw [ha];nlinarith [mul_nonneg hπ.le (show 0≤1+t by linarith [hT.1])]
  have hi : (angle t).im ≤ Real.pi := by rw [ha];nlinarith [mul_nonneg hπ.le (sub_nonneg.mpr hT.2)]
  constructor
  · rintro ⟨hn,hlog⟩;rw [←hlog,Complex.exp_log hn]
  rintro rfl;exact ⟨Complex.exp_ne_zero _,Complex.log_exp lo hi⟩

theorem unitTrig {t : ℝ} (ht : |t|≤1) {z : ℂ} (hz : trigger t z) :
    (z*z).re=compactCos t ∧ (z*z).im=compactSin t := by
  rw [(trigger_iff ht z).mp hz,←Complex.exp_add]
  have he : angle t + angle t = ((Real.pi*t:ℝ):ℂ)*I := by
    unfold angle;push_cast;ring
  rw [he]
  simp [compactCos,compactSin,ht,Complex.exp_re,Complex.exp_im]

theorem expr_im {α : Type} {U : Set (α→ℂ)} {f : α→ℂ} (h : Expr true U f) :
    T true U (fun x => (f x).im) := by
  simpa only [T,Complex.mul_re,Complex.neg_re,Complex.I_re,neg_zero,zero_mul,Complex.neg_im,
    Complex.I_im,neg_one_mul,sub_neg_eq_add,zero_add] using (Expr.re ((Expr.const (-I)).mul h))

theorem exC {α : Type} {U : Set (α→ℂ)} (P : α→ℂ→Prop)
    (H : Form true (extra U 1) (fun a => P a.1 (a.2.1 0))) :
    Form true U (fun a => ∃z,P a z) := by
  apply (Form.ex H).congr
  intro a;exact ⟨fun ⟨p,hp⟩ => ⟨_,hp⟩,fun ⟨z,hz⟩ => ⟨(fun _=>z,0),hz⟩⟩

theorem compactTrig_in_log (b : Bool) : logGraph (if b then compactSin else compactCos) := by
  intro α U t y ht hy
  let φ := if b then compactSin else compactCos
  let inside := fun a => |t a|≤1
  have hI : Form true U inside := by
    apply ((lt ht (c (-1))).neg.conj (lt (c 1) ht).neg).congr
    simp [inside,abs_le]
  let test := fun a (z : ℂ) => trigger (t a) z ∧ (if b then (z*z).im else (z*z).re) = y a
  have he : Form true U (fun a => ∃z, test a z) := by
    apply exC
    let ζ := fun w : α×Point 1 => w.2.1 0
    have hz : Expr true (extra U 1) ζ := .var (.inr ⟨.inl 0,rfl⟩)
    have hθ : Expr true (extra U 1) (fun a => angle (t a.1)) := by
      have h := (((Expr.const (Real.pi:ℂ)).mul (w ht)).div (Expr.const 2)).mul (Expr.const I)
      simpa [angle] using h
    refine ((Form.eq hz (Expr.const 0)).neg.conj (Form.eq (Expr.log rfl hz) hθ)).conj ?_
    cases b
    · exact eq (Expr.re (hz.mul hz)) (w hy)
    exact eq (expr_im (hz.mul hz)) (w hy)
  apply (either (hI.conj he) (hI.neg.conj (eq (c 0) hy))).congr
  intro a;change (inside a ∧ _ ∨ ¬inside a ∧ _) ↔ φ (t a)=y a
  by_cases h : inside a
  · simp only [h,true_and,not_true_eq_false,false_and,or_false]
    constructor
    · rintro ⟨z,hz,hv⟩
      have T := unitTrig h hz
      cases b <;> simp_all [φ,test]
    rintro e
    let z := Complex.exp (angle (t a))
    have hz := (trigger_iff h z).mpr rfl
    have H := unitTrig h hz
    refine ⟨z,hz,?_⟩;cases b <;> simp_all [φ,test]
  · have outside : ¬ |t a| ≤ 1 := h
    cases b <;> simp [φ,h,compactSin,compactCos,outside]
end EAC.ResultI.Count.HP.Local.Real14
end
