import ReflectionHost

/-! §16.3.2, lines 3210–3216. The Boolean truth lemma. Mathlib takes
the universal quantifier as primitive, so the mixed witness is used
for the existential negation of a universal formula. -/
noncomputable section
namespace IU1632.Host
open FirstOrder FirstOrder.Language
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {L : Language.{u,u}} {p : B}
  (H : Host L p) {α : Type*}

def term (x : α → Index B H.X) : L.Term α → Index B H.X
  | .var i => x i
  | .func f t => H.op f (fun i => term x (t i))

def value (x : α → Index B H.X) :
    ∀ {n}, L.BoundedFormula α n → (Fin n → Index B H.X) → B
  | _, .falsum, _ => ⊥
  | _, .equal t s, v => H.eqV (H.term (Sum.elim x v) t) (H.term (Sum.elim x v) s)
  | _, .rel r t, v => H.relV r (fun i => H.term (Sum.elim x v) (t i))
  | _, .imp φ ψ, v => (value x φ v)ᶜ ⊔ value x ψ v
  | _, .all φ, v => ⨅ y, value x φ (Fin.snoc v y)

theorem term_congr {x y : α → Index B H.X} {b : B}
    (h : ∀ i, b ≤ H.eqV (x i) (y i)) (t : L.Term α) :
    b ≤ H.eqV (H.term x t) (H.term y t) := by
  induction t with
  | var i => exact h i
  | func f t ih => exact H.op_congr f ih

private theorem cut_neg {a b c : B} (h : b ⊓ a = b ⊓ c) : b ⊓ aᶜ = b ⊓ cᶜ := by
  have t (d : B) : b ⊓ (b ⊓ d)ᶜ = b ⊓ dᶜ := by
    rw [compl_inf, inf_sup_left, inf_compl_eq_bot, bot_sup_eq]
  rw [← t a, h, t c]

private theorem cut_eq {b : B} {x y z w}
    (h : b ≤ H.eqV x y) (k : b ≤ H.eqV z w) :
    b ⊓ H.eqV x z = b ⊓ H.eqV y w := by
  have step {i j l m} (hi : b ≤ H.eqV i j) (hl : b ≤ H.eqV l m) :
      b ⊓ H.eqV i l ≤ b ⊓ H.eqV j m :=
    le_inf inf_le_left (H.trans (inf_le_left.trans (hi.trans (H.symm _ _)))
      (H.trans inf_le_right (inf_le_left.trans hl)))
  exact le_antisymm (step h k) (step (h.trans (H.symm _ _)) (k.trans (H.symm _ _)))

variable [Nonempty (Index B H.X)]

theorem value_congr (x : α → Index B H.X) {n} (φ : L.BoundedFormula α n)
    (v w : Fin n → Index B H.X) {b : B} (h : ∀ i, b ≤ H.eqV (v i) (w i)) :
    b ⊓ H.value x φ v = b ⊓ H.value x φ w := by
  have aux {m} (t : L.Term (α ⊕ Fin m)) {l r : Fin m → Index B H.X}
      (hv : ∀ i, b ≤ H.eqV (l i) (r i)) :
      b ≤ H.eqV (H.term (Sum.elim x l) t) (H.term (Sum.elim x r) t) := by
    apply H.term_congr _ t
    rintro (i|i)
    · rw [Sum.elim_inl, Sum.elim_inl, H.refl]
      exact le_top
    · exact hv i
  induction φ with
  | falsum => rfl
  | equal t s => exact H.cut_eq (aux t h) (aux s h)
  | rel r t =>
    simp only [value]
    apply le_antisymm
    · exact le_inf inf_le_left (H.rel_congr r (fun i => inf_le_left.trans (aux (t i) h))
        inf_le_right)
    · exact le_inf inf_le_left (H.rel_congr r
        (fun i => inf_le_left.trans ((aux (t i) h).trans (H.symm _ _))) inf_le_right)
  | imp φ ψ ih ik =>
    rw [value, value, inf_sup_left, inf_sup_left, cut_neg (ih v w h), ik v w h]
  | all φ ih =>
    rw [value, value, inf_iInf, inf_iInf]
    refine iInf_congr fun y => ih _ _ ?_
    intro i
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last, H.refl, le_top]
    | cast i => simpa only [Fin.snoc_castSucc] using h i

/-- The least truth value of the instances is attained by taking a
mixed witness for the negated formula. -/
theorem forall_witness (x : α → Index B H.X) {n} (φ : L.BoundedFormula α (n+1))
    (v : Fin n → Index B H.X) :
    ∃ y, H.value x φ (Fin.snoc v y) = H.value x φ.all v := by
  let f := fun y => H.value x φ (Fin.snoc v y)
  have localEq (y z : Index B H.X) : y.agree z ⊓ f y = y.agree z ⊓ f z := by
    apply H.value_congr
    intro i
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using H.fromIndex y z
    | cast i => simp only [Fin.snoc_castSucc, H.refl, le_top]
  obtain ⟨y,hy⟩ := Index.maximum (fun y => (f y)ᶜ)
    (fun y z => (cut_neg (localEq y z)).symm.le.trans inf_le_right)
  refine ⟨y, ?_⟩
  change f y = ⨅ z, f z
  simpa only [compl_compl, compl_iSup] using congrArg (fun t : B => tᶜ) hy

omit [Nonempty (Index B H.X)] in
theorem term_ground (U : Ultra B) (x : α → Index B H.X) (t : L.Term α) :
    t.realize (H.cls U ∘ x) = H.cls U (H.term x t) := by
  induction t with
  | var i => rfl
  | func f t ih =>
    simp only [Term.realize, term, ih]
    exact H.op_ground U f (fun i => H.term x (t i))

/-- The Boolean truth lemma, without any completeness requirement on U. -/
theorem truth (U : Ultra B) (x : α → Index B H.X) {n} (φ : L.BoundedFormula α n)
    (v : Fin n → Index B H.X) :
    φ.Realize (H.cls U ∘ x) (H.cls U ∘ v) ↔ U.holds (H.value x φ v) := by
  induction φ with
  | falsum => simp only [BoundedFormula.Realize, value, U.bot]
  | equal t s =>
    rw [BoundedFormula.Realize, ← Sum.comp_elim, H.term_ground, H.term_ground,
      H.cls_eq, value]
  | rel r t =>
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, H.term_ground, value]
    exact H.rel_ground U r (fun i => H.term (Sum.elim x v) (t i))
  | imp φ ψ ih ik =>
    rw [BoundedFormula.Realize, value, U.imp, ih, ik]
  | all φ ih =>
    rw [BoundedFormula.Realize, Quotient.forall]
    have step (y : Index B H.X) :
        φ.Realize (H.cls U ∘ x) (Fin.snoc (H.cls U ∘ v) (H.cls U y)) ↔
        U.holds (H.value x φ (Fin.snoc v y)) := by
      rw [← Fin.comp_snoc, ih]
    constructor
    · intro h
      obtain ⟨y, he⟩ := H.forall_witness x φ v
      rw [← he]
      exact (step y).mp (h y)
    · intro h y
      exact (step y).mpr (U.up (iInf_le _ y) h)

def formula (φ : L.Formula α) (x : α → Index B H.X) : B := H.value x φ default

def sentence (φ : L.Sentence) : B := H.formula φ default

theorem truth_formula (U : Ultra B) (φ : L.Formula α) (x : α → Index B H.X) :
    φ.Realize (H.cls U ∘ x) ↔ U.holds (H.formula φ x) := by
  have h := H.truth U x φ default
  rw [show H.cls U ∘ (default : Fin 0 → Index B H.X) = default from Subsingleton.elim _ _] at h
  exact h

theorem truth_sentence (U : Ultra B) (φ : L.Sentence) :
    (H.Ground U ⊨ φ) ↔ U.holds (H.sentence φ) := by
  have h := H.truth_formula U φ default
  rw [show H.cls U ∘ (default : Empty → Index B H.X) = default from Subsingleton.elim _ _] at h
  exact h

end IU1632.Host

#print axioms IU1632.Host.forall_witness
#print axioms IU1632.Host.truth
#print axioms IU1632.Host.truth_sentence
