module
public import LogTests
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI.Count
variable {n : ℕ} {E : Set (Point n)} {α : Type} {U : Set (α → ℂ)}

theorem equations_fin (hc : ClosedG E) : ∃ S : Finset (MvPolynomial (Coord n) ℂ),
    ∀ p : Point n, p ∈ E ↔ Torus p.2 ∧ ∀ Q ∈ S, eval (coords p) Q = 0 := by
  let I : Ideal (MvPolynomial (Coord n) ℂ) := ⨅ p : ↥E, RingHom.ker (eval (coords p.val))
  obtain ⟨S,hS⟩ := IsNoetherian.noetherian I
  change Ideal.span (↑S) = I at hS
  refine ⟨S,fun p => ⟨fun hp => ⟨hc.1 p hp,?_⟩,?_⟩⟩
  · intro Q hQ
    have h : Q ∈ I := hS ▸ Ideal.subset_span (show Q ∈ (↑S : Set _) from hQ)
    exact Ideal.mem_iInf.mp h ⟨p,hp⟩
  · rintro ⟨ht,hv⟩
    apply hc.2 p ht
    intro f hf h
    obtain ⟨Q,hQ⟩ := as_polynomial hf
    simp_rw [hQ] at h ⊢
    have hi : I ≤ RingHom.ker (eval (coords p)) := by
      rw [← hS]
      exact Ideal.span_le.mpr fun q hq => hv q hq
    exact hi (show Q ∈ I from Ideal.mem_iInf.mpr fun x => h x.val x.property)

theorem point_form (hc : ClosedG E) {p : α → Point n} (h : ∀ i, Expr true U (fun x => coords (p x) i)) :
    Form true U (fun x => p x ∈ E) := by
  obtain ⟨S,hS⟩ := equations_fin hc
  simp_rw [hS]
  exact Form.conj (Form.all _ fun i => (Form.eq (h (.inr i)) (.const 0)).neg)
    (Form.every S _ fun Q => Form.eq (Expr.poly (poly_eval Q) h) (.const 0))

variable {K : Type} [Field K] [Algebra ℂ K] {q : (Point n → ℂ) →ₐ[ℂ] K} {F : fiberRing q}
  {P : Pattern (ExpIndex n)}

abbrev PlaneData (n : ℕ) (J : Type) := (Fin n → ℝ) × (J → J → ℂ)

def inputs (n : ℕ) (J : Type) : Set (PlaneData n J → ℂ) :=
  {f | (∃ i, f = fun x => (x.1 i : ℂ)) ∨ ∃ i j, f = fun x => x.2 i j}

def LogRelation {J : Type} (R : (Fin n → ℝ) → (J → J → ℂ) → Prop) :=
  Form true (inputs n J) (fun x => R x.1 x.2)

namespace Display
variable (D : Display (q := q) F)
theorem star_form (hc : ClosedG E) (P : Pattern (ExpIndex n)) {p : α → Point n}
    (h : ∀ i, Expr true U (fun x => coords (p x) i)) :
    Form true U (fun x => D.star E P (p x)) := by
  have hh (i) := Expr.poly (b := true) (U := U) (v := fun x => (p x).1) (D.polynomial i)
    (fun j => h (.inl j))
  exact Form.conj (point_form hc h) (Form.conj
    (Form.every F.support _ fun i => (Form.eq (hh i) (.const 0)).neg)
    (Form.minimal P _ fun i => (hh i).mul
      (Expr.monExpr (v := fun x => (p x).2) (fun j => h (.inr j)) i)))

theorem log_relation (hc : ClosedG E) (P : Pattern (ExpIndex n)) :
    LogRelation (D.incidence E P) := by
  classical
  let A := PlaneData n ↥F.support
  let U := extra (inputs n ↥F.support) n
  have h (j) : Expr true U (fun x : A × Point n => coords x.2 j) := .var (Or.inr ⟨j,rfl⟩)
  have hm (i) : Expr true U (fun x : A × Point n => mon x.2.2 i) :=
    Expr.monExpr (v := fun x : A × Point n => x.2.2) (fun j => h (.inr j)) i
  have hu (i j : ↥F.support) : Expr true U (fun x : A × Point n => x.1.2 i j) :=
    .var (Or.inl ⟨_,Or.inr ⟨i,j,rfl⟩,rfl⟩)
  have hr (j) : Expr true U (fun x : A × Point n => (x.1.1 j : ℂ)) :=
    .var (Or.inl ⟨_,Or.inl ⟨j,rfl⟩,rfl⟩)
  have ht : Form true U (fun x : A × Point n => ratios F.support P x.2.2 = x.1.2) := by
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
  have hl : Form true U (fun x : A × Point n =>
      ∀ j, x.2.1 j = Complex.log (x.2.2 j) + (x.1.1 j : ℂ) * turn) :=
    Form.all _ fun j => Form.eq (h (.inl j))
      ((Expr.log rfl (h (.inr j))).add ((hr j).mul (.const _)))
  exact Form.ex ((D.star_form hc P (p := Prod.snd) h).conj (hl.conj ht))

end Display
end EAC.ResultI.Count
end
