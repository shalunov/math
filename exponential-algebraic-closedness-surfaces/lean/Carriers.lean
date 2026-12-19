module
public import Sheets7
@[expose] public section
noncomputable section
open Set Metric
namespace EAC.ResultI.Count.HP

variable {n p b : ℕ}

def DimLE (p : ℕ) (X : Set (Space n)) :=
  ∀ s : Fin (p+1) ↪ Fin n, interior ((fun x : Space n => x ∘ s) '' X) = ∅

theorem ambient (X : Set (Space n)) : DimLE n X := by
  intro s
  have h := Fintype.card_le_of_injective s s.injective
  simp at h

def code (a : Box p b) : Fin (p+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (a i).val

theorem code_injective : Function.Injective (code (p := p) (b := b)) := by
  intro a b h
  have e := Finsupp.equivFunOnFinite.symm.injective h
  exact funext fun i => Fin.ext (congrFun e i)

def polynomial (c : Box p b → ℝ) : MvPolynomial (Fin (p+1)) ℝ :=
  ∑ a, MvPolynomial.monomial (code a) (c a)

theorem coeff_polynomial (c : Box p b → ℝ) (a : Box p b) :
    (polynomial c).coeff (code a) = c a := by
  simp [polynomial,MvPolynomial.coeff_monomial,code_injective.eq_iff]

theorem evaluate (c : Box p b → ℝ) (s : RowsOf p n) (x : Space n) :
    MvPolynomial.eval (x ∘ s) (polynomial c) = ∑ a, c a * monomial s x a := by
  rw [polynomial,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

theorem empty_projection (s : RowsOf p n) {c : Box p b → ℝ} (hc : c ≠ 0)
    {X : Set (Space n)} (hs : X ⊆ zeroSet s c) :
    interior ((fun x : Space n => x ∘ s) '' X) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  let I := fun i => Ioo (y i - ε) (y i + ε)
  have hi (i) : (I i).Infinite := Ioo_infinite (by linarith)
  have hq : polynomial c = 0 := by
    apply MvPolynomial.funext_set I hi
    intro z hz
    have hb : z ∈ ball y ε := by
      rw [mem_ball,dist_eq_norm,pi_norm_lt_iff hε]
      intro i
      obtain ⟨a,b⟩ := hz i (mem_univ _)
      rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt]
      constructor <;> linarith
    obtain ⟨x,hx,rfl⟩ := he hb
    exact (evaluate c s x).trans ((hs hx : (∑ a, c a * monomial s x a) = 0).trans (map_zero _).symm)
  exact hc (funext fun a => by rw [← coeff_polynomial c a,hq]; simp)

abbrev Coeffs (n p b : ℕ) := RowsOf p n → Box p b → ℝ
def carrier (C : Coeffs n p b) := {x | ∀ s, x ∈ zeroSet s (C s)}

theorem carrier_dim {C : Coeffs n p b} (hc : ∀ s, C s ≠ 0) :
    DimLE p (carrier C) := fun s => empty_projection s (hc s) fun _ hx => hx s

def parameters (I : Type) : Set ((I → ℝ) → ℂ) := {f | ∃ i, f = fun x => (x i:ℂ)}

/-- One fixed finite formula and a fixed finite list of real parameters.
Arbitrary subfamilies are allowed. -/
def Family (b : Bool) (A : Set (Set (Space n))) :=
  ∃ (I : Type) (_ : Fintype I) (F : (I → ℝ) → Set (Space n)),
    Form b (joint (parameters I) (vars n)) (fun z => z.2 ∈ F z.1) ∧
      ∀ X ∈ A, ∃ t, F t = X

theorem singleton_family {X : Set (Space n)} (h : Form true (vars n) (fun x => x ∈ X)) :
    Family true {X} := by
  refine ⟨Empty,inferInstance,fun _ => X,?_,fun _ h => ⟨0,(mem_singleton_iff.mp h).symm⟩⟩
  exact h.subst_input id Prod.snd fun v hv => .var (Or.inr ⟨v,hv,rfl⟩)

def carriers (n p b : ℕ) : Set (Set (Space n)) :=
  {X | ∃ C : Coeffs n p b, (∀ s, C s ≠ 0) ∧ X = carrier C}

theorem family_carriers (n p b : ℕ) : Family false (carriers n p b) := by
  let I := RowsOf p n × Box p b
  let A := (I → ℝ) × Space n
  let U := joint (parameters I) (vars n)
  let co := fun (t : I → ℝ) (s : RowsOf p n) (a : Box p b) => t (s,a)
  refine ⟨I,inferInstance,fun t => carrier (co t),?_,?_⟩
  · have hc (s a) : Expr false U (fun z : A => (co z.1 s a : ℂ)) :=
      .var (Or.inl ⟨_,⟨(s,a),rfl⟩,rfl⟩)
    have hm (s : RowsOf p n) (a : Box p b) :
        Expr false U (fun z : A => (monomial s z.2 a : ℂ)) := by
      have h := Expr.monExpr (b := false) (U := U)
        (v := fun z : A => fun i => (z.2 (s i) : ℂ))
        (fun i => .var (Or.inr ⟨_,⟨s i,rfl⟩,rfl⟩)) (code a)
      simp only [monomial,Complex.ofReal_prod,Complex.ofReal_pow]
      exact h
    apply Form.all
    intro s
    have h := Form.eq (Expr.sum Finset.univ
      (fun z : A => fun a => (co z.1 s a:ℂ)*(monomial s z.2 a:ℂ))
      (fun a => (hc s a).mul (hm s a))) (.const 0)
    apply h.congr
    intro z
    change _ ↔ (∑ a, co z.1 s a * monomial s z.2 a) = 0
    rw [← Complex.ofReal_eq_zero,Complex.ofReal_sum]
    simp
  · rintro X ⟨C,_,rfl⟩
    exact ⟨fun i => C i.1 i.2,rfl⟩

end EAC.ResultI.Count.HP
end
