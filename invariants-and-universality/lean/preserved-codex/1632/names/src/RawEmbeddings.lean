import RawWitness

/-! §16.3.2, lines 3214–3216. A ground structure's elements are coded
by distinct checked ordinals. A proposed embedding is one arbitrary
well-founded name E for the graph, with tests on all raw image tuples. -/
noncomputable section
namespace IU1632.Raw
open EastonBV EastonBV.Name FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u
variable {B K : Type u} [CompleteBooleanAlgebra B] {L : Language.{u,u}} {p c : B}

def checked (B M : Type u) [CompleteBooleanAlgebra B] : Name B :=
  check (PSet.mk M label)

theorem key_mem {M : Type u} (x : M) :
    mem (check (label x)) (checked B M) = ⊤ := by
  change (⨆ j : M, (⊤ : B) ⊓ beq (check (label x)) (check (label j))) = ⊤
  exact top_unique (le_iSup_of_le x (by rw [beq_refl, top_inf_eq]))

namespace Components
variable (S : Components L B) {M : Type u}

def maps (M : Type u) (E : Name B) : B :=
  totalGraphTruth S.A (checked B M) E ⊓
  SetFormula.bankFunctionTruth S.A (checked B M) E

def edge (E : Name B) (x : M) (y : Name B) : B :=
  mem y S.A ⊓ atKey E x y

theorem images (E : Name B) (hm : c ≤ S.maps M E) :
    ∃ v : M → Name B, (∀ x, c ≤ S.edge E x (v x)) ∧
      ∀ x y, c ⊓ S.edge E x y ≤ beq y (v x) := by
  have total (x : M) : c ≤ ⨆ y, S.edge E x y := by
    have h := (hm.trans inf_le_left).trans (iInf_le _ (check (label x)))
    rw [key_mem, top_himp] at h
    exact h
  choose v hv using fun x : M => Raw.maximum (S.edge E x) (fun a b =>
    predicate_inf (fun i j => mem_congr_item i j S.A) (atKey_congr E x) a b)
  have hi (x : M) : c ≤ S.edge E x (v x) := (total x).trans_eq (hv x).symm
  refine ⟨v, hi, fun x y => ?_⟩
  have h := (hm.trans inf_le_right).trans (iInf_le _ (check (label x)))
  rw [key_mem, top_himp] at h
  have h₁ := le_himp_iff.mp (h.trans (iInf_le _ y))
  have h₂ := le_himp_iff.mp (h₁.trans (iInf_le _ (v x)))
  exact (le_inf (le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (inf_le_left.trans ((hi x).trans inf_le_left)))
    (le_inf (inf_le_right.trans inf_le_right)
      (inf_le_left.trans ((hi x).trans inf_le_right)))).trans (le_himp_iff.mp h₂)

variable [L.Structure M]

/-- Ordinary first-order embedding, including reflection of equality
and relations and preservation of every function and constant. -/
def embedding (M : Type u) [L.Structure M] (E : Name B) : B :=
  S.maps M E ⊓
  (⨅ x : M, ⨅ y : M, ⨅ a, ⨅ b, (S.edge E x a ⊓ S.edge E y b) ⇨
    agrees (beq a b) (x = y)) ⊓
  (⨅ n, ⨅ f : L.Functions n, ⨅ x : Fin n → M, ⨅ y : Fin n → Name B, ⨅ b,
    ((⨅ i, S.edge E (x i) (y i)) ⊓ S.edge E (funMap f x) b) ⇨ S.graph f y b) ⊓
  (⨅ n, ⨅ r : L.Relations n, ⨅ x : Fin n → M, ⨅ y : Fin n → Name B,
    (⨅ i, S.edge E (x i) (y i)) ⇨ agrees (S.rel r y) (RelMap r x))

/-- Elementary embedding tests the original raw bounded semantics. -/
def elementary (M : Type u) [L.Structure M] (E : Name B) : B :=
  S.maps M E ⊓
  (⨅ n, ⨅ φ : L.Formula (Fin n), ⨅ x : Fin n → M, ⨅ y : Fin n → Name B,
    (⨅ i, S.edge E (x i) (y i)) ⇨ agrees (S.formula φ y) (φ.Realize x))

end Components

theorem transfer_test {a b : B} {P : Prop} (h : c ⊓ a = c ⊓ b)
    (ha : c ≤ agrees a P) : c ≤ agrees b P := by
  by_cases ht : P
  · rw [agrees, ite_eq_left ht] at ha ⊢
    exact (cuts h le_rfl).mp ha
  · rw [agrees, ite_eq_right ht] at ha ⊢
    exact (cuts (neg_eq h) le_rfl).mp ha

namespace Attachment
variable {S : Components L B} (T : Attachment S p K) [Nonempty K]

/-- Each value of the original graph is the represented name below c.
Uniqueness holds on every subcondition including partial edges. -/
def Represents {M : Type u} (c : B) (E : Name B) (e : M → Index B K) : Prop :=
  ∀ x y, c ⊓ S.edge E x y ≤ beq y (T.D.realize (e x))

theorem liftEmbedding (hc : c ≤ p) (M : Type u) [L.Structure M] (E : Name B)
    (he : c ≤ S.embedding M E) :
    ∃ e : M → Index B K, T.Represents c E e ∧ c ≤ T.presentation.embedding e := by
  simp only [Components.embedding, le_inf_iff, le_iInf_iff, le_himp_iff] at he
  obtain ⟨⟨⟨hm,heq⟩,hf⟩,hr⟩ := he
  obtain ⟨v,hv,hu⟩ := S.images E hm
  choose e h using fun x => T.D.represent hc _ ((hv x).trans inf_le_left)
  refine ⟨e, fun x y => chain (hu x y) (inf_le_left.trans (h x)), ?_⟩
  simp only [Host.embedding, le_inf_iff, le_iInf_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y
    exact transfer_test (T.eq_match hc (h x) (h y))
      ((le_inf le_rfl (le_inf (hv x) (hv y))).trans (heq x y (v x) (v y)))
  · intro n f x
    have hg : c ≤ S.graph f (v ∘ x) (v (funMap f x)) :=
      (le_inf le_rfl (le_inf (le_iInf fun i => hv (x i)) (hv _))).trans
        (hf n f x (v ∘ x) (v (funMap f x)))
    have hi := T.output_graph f (e ∘ x)
    have hy := S.graph_congr f (x := v ∘ x) (y := T.D.realize ∘ e ∘ x)
      (fun i => h (x i)) (h (funMap f x)) hg
    change c ≤ p ⇨ beq (T.D.realize (e (funMap f x)))
      (T.D.realize (T.presentation.op f (e ∘ x)))
    rw [le_himp_iff, inf_eq_left.mpr hc]
    exact S.unique (hc.trans T.valid) f (T.D.realize ∘ e ∘ x)
      (fun _ => hc.trans (T.D.member _))
      (le_inf (hc.trans (T.D.member _)) hy) (le_inf (hc.trans (T.D.member _)) (hc.trans hi))
  · intro n r x
    exact transfer_test (T.rel_match hc r (x := v ∘ x) (v := e ∘ x) (fun i => h (x i)))
      ((le_inf le_rfl (le_iInf fun i => hv (x i))).trans (hr n r x (v ∘ x)))

theorem liftElementary (hc : c ≤ p) (M : Type u) [L.Structure M] (E : Name B)
    (he : c ≤ S.elementary M E) :
    ∃ e : M → Index B K, T.Represents c E e ∧ c ≤ T.presentation.elementary e := by
  simp only [Components.elementary, le_inf_iff, le_iInf_iff, le_himp_iff] at he
  obtain ⟨v,hv,hu⟩ := S.images E he.1
  choose e h using fun x => T.D.represent hc _ ((hv x).trans inf_le_left)
  refine ⟨e, fun x y => chain (hu x y) (inf_le_left.trans (h x)), ?_⟩
  simp only [Host.elementary, le_iInf_iff]
  intro n φ x
  exact transfer_test (T.formula_match (v ∘ x) (e ∘ x) φ hc (fun i => h (x i)))
    ((le_inf le_rfl (le_iInf fun i => hv (x i))).trans (he.2 n φ x (v ∘ x)))

end Attachment
end IU1632.Raw

#print axioms IU1632.Raw.Components.images
#print axioms IU1632.Raw.Attachment.liftEmbedding
#print axioms IU1632.Raw.Attachment.liftElementary
