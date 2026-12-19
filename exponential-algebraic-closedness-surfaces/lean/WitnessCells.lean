module
public import Dimension7
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP

variable {n : ℕ} {K : Type} [Field K] [Algebra ℂ K]
  {q : (Point n → ℂ) →ₐ[ℂ] K} {F : fiberRing q}

def pointVars (n : ℕ) : Set (Point n → ℂ) := {g | ∃ i, g = fun p => coords p i}

/-- No logarithm in the algebraic part of the witness set. -/
theorem algebraic_star {E : Set (Point n)} (hc : ClosedG E)
    (D : Display (q := q) F) (P : Pattern (ExpIndex n)) :
    Form false (pointVars n) (D.star E P) ∧ ∀ p, D.star E P p → Torus p.2 := by
  have h (j) : Expr false (pointVars n) (fun p => coords p j) := .var ⟨j,rfl⟩
  have hE : Form false (pointVars n) (fun p => p ∈ E) := by
    obtain ⟨S,hS⟩ := equations_fin hc
    simp_rw [hS]
    exact Form.conj (Form.all (fun p : Point n => fun i => p.2 i ≠ 0) fun i => (Form.eq (h (.inr i)) (.const 0)).neg)
      (Form.every S (fun p : Point n => fun Q => MvPolynomial.eval (coords p) Q = 0) fun Q => Form.eq (Expr.poly (v := coords) (poly_eval Q) h) (.const 0))
  have hh (i) := Expr.poly (b := false) (U := pointVars n) (v := Prod.fst) (D.polynomial i)
    (fun j => h (.inl j))
  exact ⟨hE.conj (Form.conj
    (Form.every F.support (fun p : Point n => fun i => D.coeffFn i p.1 ≠ 0) fun i => (Form.eq (hh i) (.const 0)).neg)
    (Form.minimal P (fun p : Point n => fun i => D.coeffFn i p.1 * mon p.2 i) fun i => (hh i).mul
      (Expr.monExpr (v := Prod.snd) (fun j => h (.inr j)) i))),fun p hp => hc.1 p hp.1⟩

def stripExp (z y : ℂ) :=
  -Real.pi < z.im ∧ z.im ≤ Real.pi ∧
  Real.exp z.re * Real.cos z.im = y.re ∧ Real.exp z.re * Real.sin z.im = y.im

theorem stripExp_iff {z y : ℂ} (hy : y ≠ 0) : stripExp z y ↔ z = Complex.log y := by
  constructor
  · rintro ⟨hl,hr,he,hi⟩
    have e : Complex.exp z = y := Complex.ext ((Complex.exp_re z).trans he)
      ((Complex.exp_im z).trans hi)
    exact (Complex.log_exp hl hr).symm.trans (congrArg Complex.log e)
  rintro rfl
  refine ⟨by rw [Complex.log_im]; exact Complex.neg_pi_lt_arg _,
    by rw [Complex.log_im]; exact Complex.arg_le_pi _,?_,?_⟩
  · rw [← Complex.exp_re,Complex.exp_log hy]
  rw [← Complex.exp_im,Complex.exp_log hy]

def raw (G : Point n → Prop) (r : Space n) (p : Point n) :=
  G p ∧ ∀ j, stripExp (p.1 j - (r j : ℂ) * turn) (p.2 j)

structure WitnessStrip (n : ℕ) where
  S : Set (Space n)
  base : Form true (vars n) (fun x => x ∈ S)
  q : ℕ
  f : Space n → Space q → Point n
  graph : Form true (joint (vars q) (joint (vars n) (pointVars n)))
    (fun z => cube z.1 ∧ z.2.1 ∈ S ∧ f z.2.1 z.1 = z.2.2)
  vertical : ∀ x ∈ S, ContinuousOn (f x) {v | cube v}
  horizontal : ∀ v, cube v → ContinuousOn (fun x => f x v) S

def RawCells (G : Point n → Prop) :=
  ∃ k : ℕ, ∃ W : Fin k → WitnessStrip n, ∀ r p,
    raw G r p ↔ ∃ i, r ∈ (W i).S ∧ ∃ v, cube v ∧ (W i).f r v = p

theorem ratio_cont (S : Finset (ExpIndex n)) (P : Pattern (ExpIndex n)) :
    ContinuousOn (ratios S P) {y | Torus y} := by
  classical
  have hm (i : ExpIndex n) : ContinuousOn (fun y : Vec n => mon y i) {y | Torus y} := by
    unfold mon
    apply continuousOn_finsetProd
    intro j _
    exact (continuous_apply j).continuousOn.pow _
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  by_cases h : pair P i.val j.val
  · simp only [ratios,ite_eq_left h]
    exact (hm _).div (hm _) fun y hy => Finset.prod_ne_zero_iff.mpr fun k _ =>
      pow_ne_zero _ (hy k)
  simp only [ratios,ite_eq_right h]
  exact continuousOn_const

variable (W : WitnessStrip n) (S : Finset (ExpIndex n)) (P : Pattern (ExpIndex n))

theorem ratio_formula :
    Form true (joint (vars W.q) (inputs n ↥S))
      (fun z => cube z.1 ∧ z.2.1 ∈ W.S ∧ ratios S P (W.f z.2.1 z.1).2 = z.2.2) := by
  classical
  let A := Space W.q × PlaneData n ↥S
  let V := joint (vars W.q) (inputs n ↥S)
  let U := extra V n
  have hg : Form true U (fun z : A × Point n =>
      cube z.1.1 ∧ z.1.2.1 ∈ W.S ∧ W.f z.1.2.1 z.1.1 = z.2) := by
    apply W.graph.subst_input id (fun z : A × Point n => (z.1.1,z.1.2.1,z.2))
    rintro _ (⟨_,⟨i,rfl⟩,rfl⟩|⟨_,(⟨_,⟨i,rfl⟩,rfl⟩|⟨_,⟨i,rfl⟩,rfl⟩),rfl⟩)
    · exact .var (Or.inl ⟨_,Or.inl ⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩)
    · exact .var (Or.inl ⟨_,Or.inr ⟨_,Or.inl ⟨i,rfl⟩,rfl⟩,rfl⟩)
    exact .var (Or.inr ⟨i,rfl⟩)
  have hm (i) : Expr true U (fun z : A × Point n => mon z.2.2 i) :=
    Expr.monExpr (v := fun z : A × Point n => z.2.2) (fun j => .var (Or.inr ⟨.inr j,rfl⟩)) i
  have hu (i j : ↥S) : Expr true U (fun z : A × Point n => z.1.2.2 i j) :=
    .var (Or.inl ⟨_,Or.inr ⟨_,Or.inr ⟨i,j,rfl⟩,rfl⟩,rfl⟩)
  have hr : Form true U (fun z : A × Point n => ratios S P z.2.2 = z.1.2.2) := by
    simp_rw [funext_iff]
    apply Form.all
    intro i
    apply Form.all
    intro j
    apply Form.eq _ (hu i j)
    by_cases hp : pair P i.val j.val
    · simp only [ratios,ite_eq_left hp]
      exact (hm i.val).div (hm j.val)
    simp only [ratios,ite_eq_right hp]
    exact .const _
  apply (Form.ex (hg.conj hr)).congr
  intro z
  constructor
  · rintro ⟨p,⟨a,b,h⟩,c⟩
    exact ⟨a,b,(congrArg (fun t : Point n => ratios S P t.2) h).trans c⟩
  rintro ⟨a,b,c⟩
  exact ⟨_,⟨a,b,rfl⟩,c⟩

def push (h : ∀ x ∈ W.S, ∀ v, cube v → Torus (W.f x v).2) : Strip n ↥S where
  S := W.S
  base := W.base
  q := W.q
  f x v := ratios S P (W.f x v).2
  graph := ratio_formula W S P
  vertical x hx := (ratio_cont S P).comp (W.vertical x hx).snd (fun v hv => h x hx v hv)
  horizontal v hv := (ratio_cont S P).comp (W.horizontal v hv).snd (fun x hx => h x hx v hv)

def Lives (G : Point n → Prop) :=
  ∀ r ∈ W.S, ∀ v, cube v → G (W.f r v) ∧
    ∀ j, (W.f r v).1 j = Complex.log ((W.f r v).2 j) + (r j:ℂ)*turn

theorem raw_strips {E : Set (Point n)} (D : Display (q := q) F)
    (ht : ∀ p, D.star E P p → Torus p.2)
    (hw : RawCells (D.star E P)) :
    ∃ k : ℕ, ∃ B : Fin k → WitnessStrip n,
      ∃ hh : ∀ i, ∀ r ∈ (B i).S, ∀ v, cube v → Torus ((B i).f r v).2,
        (∀ i, Lives (B i) (D.star E P)) ∧
        Covers (D.incidence E P) (fun i => push (B i) F.support P (hh i)) := by
  obtain ⟨k,B,hB⟩ := hw
  have hh (i : Fin k) (x) (hx : x ∈ (B i).S) (v) (hv : cube v) :
      Torus ((B i).f x v).2 := ht _ ((hB _ _).mpr ⟨i,hx,v,hv,rfl⟩).1
  have hLive (i) : Lives (B i) (D.star E P) := by
    intro r hx v hv
    obtain ⟨hg,hl⟩ := (hB r _).mpr ⟨i,hx,v,hv,rfl⟩
    exact ⟨hg,fun j => sub_eq_iff_eq_add.mp ((stripExp_iff (ht _ hg j)).mp (hl j))⟩
  refine ⟨k,B,hh,hLive,fun r u => ⟨?_,?_⟩⟩
  · rintro ⟨p,hg,hl,hu⟩
    have h : raw (D.star E P) r p := ⟨hg,fun j =>
      (stripExp_iff (ht p hg j)).mpr (sub_eq_iff_eq_add.mpr (hl j))⟩
    obtain ⟨i,hx,v,hv,e⟩ := (hB r p).mp h
    subst p
    exact ⟨i,hx,v,hv,hu⟩
  rintro ⟨i,hx,v,hv,hu⟩
  exact ⟨_,(hLive i r hx v hv).1,(hLive i r hx v hv).2,hu⟩

end EAC.ResultI.Count.HP
end
