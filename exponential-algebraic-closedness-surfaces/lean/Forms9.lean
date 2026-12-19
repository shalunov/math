module
public import Sheets9
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Geo
open Local
variable {n p b : ℕ} {α : Type} {U : Set (α → ℂ)} {flag : Bool}
abbrev RT (flag : Bool) (U : Set (α → ℂ)) (x : α → ℝ) :=
  Expr flag U (fun a => (x a : ℂ))

theorem real_power {f : α → ℝ} (hf : RT flag U f) (d : ℕ) :
    RT flag U (fun a => f a ^ d) := by
  simp only [RT,Complex.ofReal_pow]
  induction d with
  | zero => simp only [pow_zero]; exact .const _
  | succ d ih => simp_rw [pow_succ]; exact ih.mul hf

theorem jet_term {c : α → Box p b → ℝ} {z : α → Space p} {y : α → ℝ}
    (hc : ∀ a, RT flag U (fun t => c t a)) (hz : ∀ i, RT flag U (fun t => z t i))
    (hy : RT flag U y) (r : ℕ) :
    RT flag U (fun t => jet (c t) r (z t,y t)) := by
  simp only [RT,jet,Complex.ofReal_sum,Complex.ofReal_mul]
  apply Expr.sum
  intro a
  have he : RT flag U (fun t => ∏ i, z t i ^ (a i.succ).val) := by
    let e : ExpIndex p := Finsupp.equivFunOnFinite.symm fun i => (a i.succ).val
    have h := Expr.monExpr (b := flag) (U := U) (v := fun t i => (z t i : ℂ)) hz e
    simpa [RT,mon,e] using h
  exact (((hc a).mul he).mul (.const _)).mul (real_power hy _)

theorem sheet_form {c : α → Coeffs n p b} {x : α → Space n}
    (hc : ∀ i a, RT flag U (fun t => c t i a)) (hx : ∀ i, RT flag U (fun t => x t i))
    (s : Fin p ↪ Fin n) (r : Fin n → Fin b) :
    Form flag U (fun t => x t ∈ sheet (c t) s r) := by
  classical
  apply Form.all
  intro j
  by_cases hj : j ∈ range s
  · exact (Form.eq (Expr.const 0) (.const 0)).congr fun _ =>
      iff_of_true rfl (fun h => (h hj).elim)
  have h := jet_term (z := fun t => base s (x t))
    (c := fun t => c t (row s j)) (hc (row s j)) (fun i => hx (s i)) (hx j)
  apply ((Form.eq (h (r j).val) (.const 0)).conj (Form.eq (h ((r j).val+1)) (.const 0)).neg).congr
  intro t
  simp [test,hj]

theorem sheet_alg (c : Coeffs n p b) (s : Fin p ↪ Fin n) (r : Fin n → Fin b) :
    Form false (vars n) (fun x => x ∈ sheet c s r) :=
  sheet_form (U := vars n) (flag := false) (x := id) (c := fun _ => c) (fun _ _ => .const _)
    (fun i => .var ⟨i,rfl⟩) s r

theorem ball_alg {x : α → Space n} (hx : ∀ i, RT false U (fun t => x t i))
    (a : Space n) {ε : ℝ} (he : 0 < ε) :
    Form false U (fun t => x t ∈ ball a ε) := by
  have h : Form false U (fun t => ∀ i, a i - ε < x t i ∧ x t i < a i + ε) := by
    apply Form.all
    intro i
    simpa using (Form.lt (.const (↑(a i-ε):ℂ)) (hx i)).conj
      (Form.lt (hx i) (.const (↑(a i+ε):ℂ)))
  apply h.congr
  intro t
  rw [mem_ball,← box_iff he]
  unfold box
  apply forall_congr'
  intro i
  rw [Real.dist_eq,abs_lt]
  constructor <;> intro e <;> constructor <;> linarith

theorem graph_alg {M : Set (Space n)} (hm : Form false (vars n) (fun x => x ∈ M))
    (s : Fin p ↪ Fin n) (a : Space p) (x : Space n) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    Form false (joint (vars p) (vars n)) (fun z => z.1 ∈ ball a δ ∧
      (z.2 ∈ ball x ε ∧ z.2 ∈ M) ∧ base s z.2 = z.1) := by
  let V := joint (vars p) (vars n)
  have h1 (i) : RT false V (fun t => t.1 i) := .var (Or.inl ⟨_,⟨i,rfl⟩,rfl⟩)
  have h2 (i) : RT false V (fun t => t.2 i) := .var (Or.inr ⟨_,⟨i,rfl⟩,rfl⟩)
  refine (ball_alg (x := Prod.fst) h1 a hd).conj
    (((ball_alg (x := Prod.snd) h2 x he).conj
      (hm.subst_input id Prod.snd (fun _ h => .var (Or.inr ⟨_,h,rfl⟩)))).conj ?_)
  simp_rw [funext_iff]
  apply Form.all
  intro i
  exact (Form.eq (h2 (s i)) (h1 i)).congr fun _ => Complex.ofReal_inj

end EAC.ResultI.Count.HP.Geo
end
