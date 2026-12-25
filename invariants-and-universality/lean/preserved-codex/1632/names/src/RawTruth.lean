import RawAttachment

/-! §16.3.2, lines 3210–3216. Compare Boolean values over the full
raw domain with the checked presentation, before taking any quotient. -/
noncomputable section
namespace IU1632.Raw
open EastonBV EastonBV.Name FirstOrder FirstOrder.Language
universe u
variable {B K : Type u} [CompleteBooleanAlgebra B] {L : Language.{u,u}} {p c : B}

theorem cuts {a b d : B} (h : c ⊓ a = c ⊓ b) (hd : d ≤ c) : d ≤ a ↔ d ≤ b :=
  ⟨fun ha => ((le_inf hd ha).trans_eq h).trans inf_le_right,
   fun hb => ((le_inf hd hb).trans_eq h.symm).trans inf_le_right⟩

theorem restrict_eq {a b : B} (h : ∀ d, d ≤ c → (d ≤ a ↔ d ≤ b)) :
    c ⊓ a = c ⊓ b :=
  le_antisymm (le_inf inf_le_left ((h _ inf_le_left).mp inf_le_right))
    (le_inf inf_le_left ((h _ inf_le_left).mpr inf_le_right))

theorem neg_eq {a b : B} (h : c ⊓ a = c ⊓ b) : c ⊓ aᶜ = c ⊓ bᶜ := by
  have step (x : B) : c ⊓ (c ⊓ x)ᶜ = c ⊓ xᶜ := by
    rw [compl_inf, inf_sup_left, inf_compl_eq_bot, bot_sup_eq]
  rw [← step a, h, step b]

namespace Attachment
variable {S : Components L B} (T : Attachment S p K) [Nonempty K]

theorem eq_match (hc : c ≤ p) {x y : Name B} {i j : Index B K}
    (hx : c ≤ beq x (T.D.realize i)) (hy : c ≤ beq y (T.D.realize j)) :
    c ⊓ beq x y = c ⊓ T.presentation.eqV i j := by
  refine restrict_eq fun d hd => ?_
  change d ≤ beq x y ↔ d ≤ p ⇨ beq (T.D.realize i) (T.D.realize j)
  rw [le_himp_iff, inf_eq_left.mpr (hd.trans hc)]
  exact ⟨fun h => chain (flip (hd.trans hx)) (chain h (hd.trans hy)),
    fun h => chain (hd.trans hx) (chain h (flip (hd.trans hy)))⟩

theorem rel_match (hc : c ≤ p) {n} (r : L.Relations n)
    {x : Fin n → Name B} {v : Fin n → Index B K}
    (h : ∀ i, c ≤ beq (x i) (T.D.realize (v i))) :
    c ⊓ S.rel r x = c ⊓ T.presentation.relV r v := by
  have he := tuple_congr x (T.D.realize ∘ v) h
  refine restrict_eq fun d hd => ?_
  change d ≤ mem (tuple x) (S.relations r) ↔
    d ≤ p ⊓ mem (tuple (T.D.realize ∘ v)) (S.relations r)
  exact ⟨fun hx => le_inf (hd.trans hc) (substitute (hd.trans he) hx),
    fun hv => substitute (flip (hd.trans he)) (hv.trans inf_le_right)⟩

omit [Nonempty K] in
theorem snoc_eq {n} {v : Fin n → Name B} {w : Fin n → Index B K}
    (h : ∀ i, c ≤ beq (v i) (T.D.realize (w i))) {y : Name B} {z : Index B K}
    (he : c ≤ beq y (T.D.realize z)) :
    ∀ i, c ≤ beq ((Fin.snoc v y : Fin (n+1) → Name B) i)
      (T.D.realize ((Fin.snoc w z : Fin (n+1) → Index B K) i)) := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using he
  | cast i => simpa only [Fin.snoc_castSucc] using h i

variable {α : Type*}

theorem value_match (x : α → Name B) (u : α → Index B K) {n}
    (φ : L.BoundedFormula α n) (v : Fin n → Name B) (w : Fin n → Index B K)
    (hc : c ≤ p) (hx : ∀ i, c ≤ beq (x i) (T.D.realize (u i)))
    (hv : ∀ i, c ≤ beq (v i) (T.D.realize (w i))) :
    c ⊓ S.value x φ v = c ⊓ T.presentation.value u φ w := by
  induction φ generalizing c with
  | falsum => rfl
  | equal t s =>
    have h (i) : c ≤ beq (Sum.elim x v i) (T.D.realize (Sum.elim u w i)) := by
      cases i with
      | inl i => exact hx i
      | inr i => exact hv i
    exact T.eq_match hc (T.term_match hc h t) (T.term_match hc h s)
  | rel r t =>
    have h (i) : c ≤ beq (Sum.elim x v i) (T.D.realize (Sum.elim u w i)) := by
      cases i with
      | inl i => exact hx i
      | inr i => exact hv i
    exact T.rel_match hc r (x := fun i => S.term (Sum.elim x v) (t i))
      (v := fun i => T.presentation.term (Sum.elim u w) (t i))
      (fun i => T.term_match hc h (t i))
  | imp φ ψ ih ik =>
    erw [Components.value, Host.value, inf_sup_left, inf_sup_left,
      neg_eq (ih v w hc hx hv), ik v w hc hx hv]
  | @all n φ ih =>
    erw [Components.value, Host.value, allNameAll]
    refine restrict_eq fun d hd => ⟨fun hf => ?_, fun hf => ?_⟩
    · apply le_iInf
      intro z
      have hm := (hd.trans hc).trans (T.D.member z)
      have ha := le_himp_iff.mp (hf.trans (iInf_le _ (T.D.realize z)))
      have he := ih (Fin.snoc v (T.D.realize z)) (Fin.snoc w z) hc hx (T.snoc_eq hv same)
      exact (cuts he hd).mp ((le_inf le_rfl hm).trans ha)
    · apply le_iInf
      intro y
      apply le_himp_iff.mpr
      have hl : d ⊓ mem y S.A ≤ c := inf_le_left.trans hd
      obtain ⟨z,hz⟩ := T.D.represent (hl.trans hc) y inf_le_right
      have he := ih (Fin.snoc v y) (Fin.snoc w z) (hl.trans hc)
        (fun i => hl.trans (hx i)) (T.snoc_eq (fun i => hl.trans (hv i)) hz)
      exact (cuts he le_rfl).mpr (inf_le_left.trans (hf.trans (iInf_le _ z)))

theorem formula_match (x : α → Name B) (u : α → Index B K) (φ : L.Formula α)
    (hc : c ≤ p) (hx : ∀ i, c ≤ beq (x i) (T.D.realize (u i))) :
    c ⊓ S.formula φ x = c ⊓ T.presentation.formula φ u :=
  T.value_match x u φ default default hc hx (fun i => Fin.elim0 i)

theorem sentence_match (φ : L.Sentence) :
    p ⊓ S.sentence φ = p ⊓ T.presentation.sentence φ :=
  T.formula_match default default φ le_rfl (fun i => Empty.elim i)

end Attachment
end IU1632.Raw

#print axioms IU1632.Raw.Attachment.value_match
#print axioms IU1632.Raw.Attachment.sentence_match
