module
public import ReverseAtoms14
public import PrincipalUltra14
public import Inverse13
@[expose] public section
noncomputable section
open Set Function FirstOrder FirstOrder.Language
namespace EAC.ResultI.Count.HP.Local.Real14
open EAC.ResultI.Count.HP.Uniform
variable {α β γ : Type} {U : Set (α→ℂ)} {n : ℕ}

theorem atom_in_log (f : Fn n) {v : α→Fin n→ℝ} (hv : V true U v)
    {y : α→ℝ} (hy : T true U y) : Form true U (fun a => interpret f (v a)=y a) := by
  cases f with
  | plus => exact eq (by simpa [T,Term,interpret,Complex.ofReal_add] using (hv 0).add (hv 1)) hy
  | minus => exact eq (sub (hv 0) (hv 1)) hy
  | times => exact eq (by simpa [T,Term,interpret,Complex.ofReal_mul] using (hv 0).mul (hv 1)) hy
  | inv => simpa [interpret,one_div] using eq (div (c 1) (hv 0)) hy
  | ltFlag =>
    let p := lt (hv 0) (hv 1)
    apply (either (p.conj (eq (c 1) hy)) (p.neg.conj (eq (c 0) hy))).congr
    intro a;by_cases e : v a 0<v a 1 <;> simp [interpret,e]
  | exp => exact exponential_in_log (hv 0) hy
  | sinR => exact compactTrig_in_log true (hv 0) hy
  | cosR => exact compactTrig_in_log false (hv 0) hy

theorem symbol_in_log (f : parLang.Functions n) {v : α→Fin n→ℝ} (hv : V true U v)
    {y : α→ℝ} (hy : T true U y) : Form true U (fun a => Structure.funMap f (v a)=y a) := by
  rcases f with f|f
  · exact atom_in_log f hv hy
  cases n with
  | zero => exact eq (c (f : ℝ)) hy
  | succ n => exact f.elim

/-- Even when nested first-order real-function terms do not correspond to
literal project terms, their *graphs* are available by finitely many genuine
existentially bound real witnesses. -/
theorem term_in_log (p : parLang.Term β) {v : α→β→ℝ} (hv : V true U v)
    {y : α→ℝ} (hy : T true U y) : Form true U (fun a => p.realize (v a)=y a) := by
  induction p generalizing α with
  | var j => exact eq (hv j) hy
  | @func n f ts ih =>
    let P := fun a (s : Space n) => (∀i,(ts i).realize (v a)=s i) ∧ Structure.funMap f s=y a
    have H : Form true U (fun a => ∃s,P a s) := by
      apply exV
      exact (Form.all _ (fun i => ih i (fun j => old (hv j) n) (freshV true U n i))).conj
        (symbol_in_log f (freshV true U n) (old hy n))
    apply H.congr
    intro a
    constructor
    · rintro ⟨s,hs,e⟩
      change Structure.funMap f (fun i => (ts i).realize (v a))=y a
      rw [funext hs];exact e
    intro e;exact ⟨_,fun _ => rfl,e⟩

theorem bound_in_log (φ : parLang.BoundedFormula β n) {v : α→β→ℝ} (hv : V true U v)
    {b : α→Fin n→ℝ} (hb : V true U b) : Form true U (fun a => φ.Realize (v a) (b a)) := by
  induction φ generalizing α with
  | falsum => exact ((eq (c 0) (c 0)).neg).congr (fun _ => by simp [BoundedFormula.Realize])
  | equal p q =>
    let w := fun a => Sum.elim (v a) (b a)
    have hw : V true U w := fun i => by cases i with | inl j => exact hv j | inr j => exact hb j
    let H : Form true U (fun a => ∃y, p.realize (w a)=y ∧ q.realize (w a)=y) := by
      apply ex
      exact (term_in_log p (Uniform.wv hw) (fresh true U)).conj (term_in_log q (Uniform.wv hw) (fresh true U))
    exact H.congr (fun _ => by simp [w,BoundedFormula.Realize,eq_comm])
  | rel f ts => rcases f with f|f <;> exact f.elim
  | imp _ _ hp hq => exact imp (hp hv hb) (hq hv hb)
  | @all n φ ih =>
    apply allR
    apply ih (Uniform.wv hv)
    intro j;cases j using Fin.lastCases with
    | last => simpa using fresh true U
    | cast i => simpa using Uniform.w (hb i)

theorem formula_in_log (φ : parLang.Formula β) {v : α→β→ℝ} (hv : V true U v) :
    Form true U (fun a => φ.Realize (v a)) :=
  bound_in_log φ hv (fun i => i.elim0)

/-- The real reduct is not merely a convenient *upper bound*: its entire
first-order binary language has an interpretation back in the original gate. -/
theorem real_binary {m : ℕ} {P : Space m→ℝ→Prop}
    (h : DP (fun v : Option (Fin m)→ℝ => P (v∘some) (v none))) : Binary P := by
  obtain ⟨φ,hφ⟩ := h
  intro α U x t hx ht
  let v := fun a => Option.elim' (t a) (x a)
  apply (formula_in_log φ (v := v) (fun j => by cases j with | none => exact ht | some i => exact hx i)).congr
  exact fun a => (Set.ext_iff.mp hφ (v a)).symm

theorem binary_iff_real {m : ℕ} (P : Space m→ℝ→Prop) :
    Binary P ↔ DP (fun v : Option (Fin m)→ℝ => P (v∘some) (v none)) :=
  ⟨binary_real,real_binary⟩

theorem unary_iff_real : Unary ↔ ∀ {m : ℕ} (P : Space m→ℝ→Prop),
    DP (fun v : Option (Fin m)→ℝ => P (v∘some) (v none)) →
    ∃K,∀x,interior {t | P x t}=∅ → Size (P x) K :=
  ⟨fun H _ P hp => H (real_binary hp),fun H _ _ hp => H _ (binary_real hp)⟩
end EAC.ResultI.Count.HP.Local.Real14
end
