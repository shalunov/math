import GatesChain1634
import Faces1634

/-! §16.3.4. A simultaneous bound for both sections at a given
index, before the comparison with the final Cohen forcing. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1634
open Cardinal Set EastonGround IU1631 IU1632
universe u

theorem cohenBounds {g : IU1635.Gates K3.{u} K1}
    (prep : IU1635.Preparation K2.{u} K3 K1) (hcc : g.CC)
    (A : C K2.{u} → C K2.{u} → Index (PosetRO g.Full) (C K2.{u})) :
    ∃ b : C K2.{u} → Index (PosetRO g.Full) (C K2.{u}),
      ∀ i j, j ≤ i → ∀ k a,
        (b i).piece k ⊓ (A i j).piece a ≠ ⊥ ∨
        (b i).piece k ⊓ (A j i).piece a ≠ ⊥ → a ≤ k := by
  have : Nonempty (C K2.{u}) := colorNonempty inf2
  suffices ∀ i : C K2.{u}, ∃ b : Index (PosetRO g.Full) (C K2.{u}),
      ∀ j, j ≤ i → ∀ k a,
        b.piece k ⊓ (A i j).piece a ≠ ⊥ ∨
        b.piece k ⊓ (A j i).piece a ≠ ⊥ → a ≤ k from Classical.axiomOfChoice this
  intro i
  let J := Iic i ⊕ Iic i
  have hs := smallSlice inf1 i
  have hJ : #J ≤ K1 := by
    unfold J
    simp only [mk_sum, lift_id]
    exact (add_le_add hs hs).trans_eq (add_eq_self inf1)
  let f : J → Index (PosetRO g.Full) (C K2.{u}) :=
    Sum.elim (fun j => A i j.val) (fun j => A j.val i)
  let E (k : C K2.{u}) := (⨆ t : J, ⨆ x : Ioi k, (f t).piece x.val)ᶜ
  have hc := gatesMiddle prep hcc J hJ (fun t => (f t).piece)
    (fun t => (f t).total) (fun t _ _ h => (f t).apart h)
  have he : (⨆ k, E k) = ⊤ := by
    simpa only [CofEvent,compl_iInf,compl_bot,E] using
      congrArg (fun q : PosetRO g.Full => qᶜ) hc
  obtain ⟨b,hb⟩ := Index.select E he.ge
  refine ⟨b,fun j hj k a h => le_of_not_gt fun ha => ?_⟩
  have bound (t : J) : b.piece k ⊓ (f t).piece a = ⊥ := by
    have hk : b.piece k ≤ E k := by simpa only [top_inf_eq] using hb k
    apply bot_unique
    have hf : (f t).piece a ≤ ⨆ s : J, ⨆ x : Ioi k, (f s).piece x.val :=
      le_iSup_of_le t (le_iSup (fun x : Ioi k => (f t).piece x.val) ⟨a,ha⟩)
    exact (inf_le_inf hk hf).trans compl_inf_eq_bot.le
  exact h.elim (fun hn => hn (bound (.inl ⟨j,hj⟩)))
    (fun hn => hn (bound (.inr ⟨j,hj⟩)))

end IU1634

#print axioms IU1634.cohenBounds
