import BHD
import BHPush

/-! Measurability on the quotient base suffices for the pushout.
The section is only used to evaluate products. No measurability
on the original presentation or on the central image is required. -/
namespace Blocks
open Cardinal
variable {k A B L : Type} [Field k] [AddCommGroup A] [Module k A]
    [MeasurableSpace k] [MeasurableSingletonClass k] [Countable k]
    {m : A →ₗ[k] A →ₗ[k] A} {lie : Bool} {T : Set (Term k × Term k)} {n : ℕ}

variable (K : Submodule k A) (ann : Ann m K) (Φ : A →ₗ[k] (ℕ → k))

def RegularBase [MeasurableSpace (A ⧸ K)] : Prop :=
  StandardBorelSpace (A ⧸ K) ∧
  Measurable (fun p : (A ⧸ K) × (A ⧸ K) => p.1 + p.2) ∧
  Measurable (fun p : A ⧸ K => -p) ∧
  (∀ r : k, Measurable (fun p : A ⧸ K => r • p)) ∧
  Measurable (fun p : (A ⧸ K) × (A ⧸ K) => pushMap K Φ (lifted K ann p.1 p.2))

omit [Countable k] [MeasurableSingletonClass k] in
theorem regularBase_of_section [MeasurableSpace (A ⧸ K)] [StandardBorelSpace (A ⧸ K)]
    (s : (A ⧸ K) → A) (hs : ∀ q, K.mkQ (s q) = q)
    (add : Measurable (fun p : (A ⧸ K) × (A ⧸ K) => p.1 + p.2))
    (neg : Measurable (fun p : A ⧸ K => -p))
    (smul : ∀ r : k, Measurable (fun p : A ⧸ K => r • p))
    (mul : Measurable (fun p : (A ⧸ K) × (A ⧸ K) => K.mkQ (m (s p.1) (s p.2))))
    (val : Measurable (fun p : (A ⧸ K) × (A ⧸ K) => Φ (m (s p.1) (s p.2)))) :
    RegularBase K ann Φ := by
  refine ⟨inferInstance,add,neg,smul,?_⟩
  have eq (x y : A ⧸ K) : lifted K ann x y = m (s x) (s y) :=
    (congrArg₂ (fun a b => lifted K ann a b) (hs x).symm (hs y).symm).trans
      (lifted_mk K ann (s x) (s y))
  simp only [eq]
  exact mul.prodMk val

theorem push_regular [MeasurableSpace (A ⧸ K)] (hr : RegularBase K ann Φ) :
    @Regular k _ (pushout K ann Φ) (inferInstanceAs
      (MeasurableSpace ((A ⧸ K) × (ℕ → k)))) := by
  obtain ⟨std,add,neg,smul,mul⟩ := hr
  let Q := A ⧸ K
  let V := Q × (ℕ → k)
  have l : Measurable (fun p : V × V => (p.1.1,p.2.1)) :=
    measurable_fst.fst.prodMk measurable_snd.fst
  have r : Measurable (fun p : V × V => (p.1.2,p.2.2)) :=
    measurable_fst.snd.prodMk measurable_snd.snd
  refine ⟨?_,?_,?_,?_,?_⟩
  · change StandardBorelSpace V
    infer_instance
  · exact (add.comp l).prodMk ((d_add k).comp r)
  · exact (neg.comp measurable_fst).prodMk ((d_neg k).comp measurable_snd)
  · intro a
    exact ((smul a).comp measurable_fst).prodMk ((d_smul k a).comp measurable_snd)
  · exact mul.comp l

theorem borel_pushout (he : Exact lie T n) (hm : Models lie T m) (g : B × L → A)
    (gen : Width.AlgGenerates m g) (del : Width.BlockDeletes m g Prod.fst)
    (hL : #L ≤ ℵ₀) (top : ∀ v, word m n v ∈ K)
    (inv : ∀ s : Set B, ∀ x ∈ K, retain gen del s x ∈ K)
    [MeasurableSpace (A ⧸ K)] (hr : RegularBase K ann Φ) :
    ∃ H : Algebra k, ∃ _ : MeasurableSpace H.V, Regular H ∧ Member lie T n ℵ₀ H.op ∧
      ∃ p : A →ₗ[k] H.V, (∀ x y, p (m x y) = H.op (p x) (p y)) ∧
        ∀ x, p x = 0 ↔ x ∈ K ∧ Φ x = 0 :=
  ⟨pushout K ann Φ,_,push_regular K ann Φ hr,
    push_member K ann Φ he hm g gen del hL top inv,pushMap K Φ,
    pushMap_hom K ann Φ,pushMap_zero K Φ⟩

end Blocks
