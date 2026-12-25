import RawOutside

/-! Simultaneous raw name, nonempty domain, and atomic rules for the
extension on the whole Boolean algebra. -/
noncomputable section
namespace IU1632.Raw
open EastonBV EastonBV.Name FirstOrder FirstOrder.Language Cardinal
universe u
variable {B K : Type u} [CompleteBooleanAlgebra B] {L : Language.{u,u}} {p c : B}

private theorem on_parts {b : B} (h : p ≤ b) (k : pᶜ ≤ b) : b = ⊤ :=
  top_unique (sup_compl_eq_top.ge.trans (sup_le h k))

private theorem both {a b : B} (h : p ⊓ a = p ⊓ b) (k : pᶜ ⊓ a = pᶜ ⊓ b) : a = b := by
  calc
    a = (p ⊔ pᶜ) ⊓ a := by rw [sup_compl_eq_top, top_inf_eq]
    _ = b := by rw [inf_sup_right, h, k, ← inf_sup_right, sup_compl_eq_top, top_inf_eq]

private theorem field_mem {x y : Name B} (h : c ≤ beq x y) (z : Name B) :
    c ⊓ mem z x = c ⊓ mem z y := by
  rw [beq_iff] at h
  exact le_antisymm (le_inf inf_le_left (mem_congr_set (h.trans inf_le_left)))
    (le_inf inf_le_left (mem_congr_set (h.trans inf_le_right)))

theorem Roster.expanded_off {A : Name B} (D : Roster A p K) [Nonempty K] :
    pᶜ ≤ beq D.expanded (insertTop empty empty) := by
  apply ext_le
  · intro x
    rw [D.mem_expanded, mem_singleton_read, inf_iSup_eq]
    exact iSup_le fun i => chain inf_le_right (inf_le_left.trans (D.off i))
  · intro x
    rw [D.mem_expanded, mem_singleton_read]
    let i := Classical.arbitrary K
    exact le_iSup_of_le i (chain inf_le_right (inf_le_left.trans (flip (D.off i))))

variable {s : Name B} {κ : Cardinal.{u}}

/-- A single W-name for the extension, with all atomic values on every
mixed tuple. The original structure name survives unchanged on p. -/
theorem Attachment.namedExtension [Nonempty K] (T : Attachment (decode L s) p K)
    (hs : p ≤ hostValue L κ s) :
    ∃ t : Name B, p ≤ beq t s ∧ Branch pᶜ t (onePoint L B) ∧
      reads (Keys L) t = ⊤ ∧ (decode L t).lawful = ⊤ ∧
      beq (decode L t).A T.D.expanded = ⊤ ∧
      (⨆ y, mem y (decode L t).A) = ⊤ ∧
      (∀ {n} (r : L.Relations n) (x : Fin n → Index B K),
        (decode L t).rel r (T.D.realize ∘ x) = T.presentation.relV r x) ∧
      (∀ {n} (f : L.Functions n) (x : Fin n → Index B K) (y : Index B K),
        (decode L t).graph f (T.D.realize ∘ x) (T.D.realize y) =
          T.presentation.eqV (T.presentation.op f x) y) := by
  obtain ⟨t, ht, hp, hq⟩ := outside (L := L) (hs.trans (inf_le_left.trans inf_le_left))
  have ha : beq (decode L t).A T.D.expanded = ⊤ :=
    on_parts (chain (hp.2 none) (flip T.D.expanded_eq))
      (chain (hq.2 none) (flip T.D.expanded_off))
  refine ⟨t, ht, hq, on_parts hp.1 hq.1, on_parts (hp.valid T.valid)
    (hq.valid (onePoint_lawful L)), ha, ?_, ?_, ?_⟩
  · have e := fun x => field_mem ha.ge x
    simp only [top_inf_eq] at e
    exact (iSup_congr e).trans T.D.expanded_nonempty
  · intro n r x
    rw [T.relation_extension]
    unfold Components.rel
    have hr : p ≤ beq ((decode L t).relations r) ((decode L s).relations r) :=
      hp.2 (some (.inr ⟨n,r⟩))
    have h0 : pᶜ ≤ beq ((decode L t).relations r) empty := hq.2 (some (.inr ⟨n,r⟩))
    apply both (p := p)
    · rw [field_mem hr, ← inf_assoc, inf_idem]
    · rw [field_mem h0, mem_empty_read, inf_bot_eq, ← inf_assoc, compl_inf_eq_bot, bot_inf_eq]
  · intro n f x y
    rw [T.graph_extension]
    unfold Components.graph
    have hf : p ≤ beq ((decode L t).functions f) ((decode L s).functions f) :=
      hp.2 (some (.inl ⟨n,f⟩))
    have h0 : pᶜ ≤ beq ((decode L t).functions f)
        (insertTop (pair (tuple (n := n) fun _ => empty) empty) empty) :=
      hq.2 (some (.inl ⟨n,f⟩))
    apply both (p := p)
    · rw [field_mem hf, himp_eq, inf_sup_left, inf_compl_eq_bot, sup_bot_eq]
    · rw [field_mem h0, mem_singleton_read, himp_eq, inf_eq_left.mpr (le_sup_right : pᶜ ≤ _ ⊔ pᶜ)]
      exact inf_eq_left.mpr (pair_congr (tuple_congr _ _ (fun i => T.D.realize_off (x i)))
        (T.D.realize_off y))

end IU1632.Raw

#print axioms IU1632.Raw.Roster.expanded_off
#print axioms IU1632.Raw.Attachment.namedExtension
