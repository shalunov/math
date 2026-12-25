import IUCountable

/-! Countably many relation and function symbols in each finite arity.
A constant is a nullary function, encoded by a unary graph relation. -/
open Function
namespace InvariantsUniversality.ShaniFilter
noncomputable section

abbrev SignatureCode (L F : ℕ → Type) :=
  ((k : ℕ) → L k → (Fin k → ℕ) → Bool) × ((k : ℕ) → F k → (Fin k → ℕ) → ℕ)

variable {L F : ℕ → Type}

def signatureIso (x y : SignatureCode L F) : Prop :=
  ∃ σ : Equiv.Perm ℕ,
    (∀ k (r : L k) t, x.1 k r t = y.1 k r (σ ∘ t)) ∧
     ∀ k (f : F k) t, σ (x.2 k f t) = y.2 k f (σ ∘ t)

private def symbol (L F : ℕ → Type) : ℕ → Type
  | 0 => L 0
  | k+1 => L (k+1) ⊕ F k

private def bitAt (x : SignatureCode L F) :
    (k : ℕ) → symbol L F k → (Fin k → ℕ) → Bool
  | 0, r, t => x.1 0 r t
  | k+1, .inl r, t => x.1 (k+1) r t
  | k+1, .inr f, t => decide (t 0 = x.2 k f (Fin.tail t))

variable [∀ k, Countable (L k)] [∀ k, Countable (F k)]

private local instance (k : ℕ) : Encodable (symbol L F k) :=
  @Encodable.ofCountable _ (by cases k <;> unfold symbol <;> infer_instance)

def graphCode (x : SignatureCode L F) : Table := fun ⟨k,i,t⟩ =>
  match Encodable.decode (α := symbol L F k) i with
  | none => false
  | some r => bitAt x k r t

theorem graphCode_measurable : Measurable (graphCode (L := L) (F := F)) := by
  apply Measurable.of_eval
  rintro ⟨k,i,t⟩
  simp only [graphCode]
  cases Encodable.decode (α := symbol L F k) i with
  | none => exact measurable_const
  | some r =>
    cases k with
    | zero => exact measurable_fst.eval.eval.eval
    | succ k =>
      change L (k+1) ⊕ F k at r
      cases r with
      | inl r => exact measurable_fst.eval.eval.eval
      | inr f =>
        exact (measurable_of_countable (fun j : ℕ => decide (t 0 = j))).comp
          (measurable_snd.eval.eval.eval)

private theorem graph_preserves (x y : SignatureCode L F) (σ : Equiv.Perm ℕ) :
    Preserves (graphCode x) (graphCode y) σ ↔
      ∀ k (r : symbol L F k) t, bitAt x k r t = bitAt y k r (σ ∘ t) := by
  constructor
  · intro h k r t
    simpa [graphCode, Encodable.encodek] using h k (Encodable.encode r) t
  · intro h k i t
    simp only [graphCode]
    cases Encodable.decode (α := symbol L F k) i with
    | none => rfl
    | some r => exact h k r t

theorem graphCode_iso (x y : SignatureCode L F) :
    signatureIso x y ↔ Iso (graphCode x) (graphCode y) := by
  unfold signatureIso Iso
  apply exists_congr
  intro σ
  rw [graph_preserves]
  constructor
  · rintro ⟨hr,hf⟩ k r t
    cases k with
    | zero => exact hr 0 r t
    | succ k =>
      change L (k+1) ⊕ F k at r
      cases r with
      | inl r => exact hr (k+1) r t
      | inr f =>
        apply Bool.eq_iff_iff.mpr
        change decide (t 0 = x.2 k f (Fin.tail t)) = true ↔
          decide (σ (t 0) = y.2 k f (σ ∘ Fin.tail t)) = true
        rw [decide_eq_true_eq, decide_eq_true_eq, ← hf, σ.injective.eq_iff]
  · intro h
    constructor
    · intro k r t
      cases k with
      | zero => exact h 0 r t
      | succ k => exact h (k+1) (Sum.inl r) t
    · intro k f t
      let v : Fin (k+1) → ℕ := Fin.cons (x.2 k f t) t
      have e := h (k+1) (Sum.inr f) v
      change decide (v 0 = x.2 k f (Fin.tail v)) =
        decide (σ (v 0) = y.2 k f (σ ∘ Fin.tail v)) at e
      simpa [v] using e

theorem classifiable_of_signature {Y : Type} [MeasurableSpace Y] {R : Y → Y → Prop}
    (c : Y → SignatureCode L F) (hc : Measurable c)
    (h : ∀ y z, R y z ↔ signatureIso (c y) (c z)) : Classifiable R :=
  ⟨graphCode ∘ c,graphCode_measurable.comp hc,fun y z => (h y z).trans (graphCode_iso _ _)⟩

end
end InvariantsUniversality.ShaniFilter
