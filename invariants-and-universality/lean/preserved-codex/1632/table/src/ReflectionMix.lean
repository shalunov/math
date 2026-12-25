import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! §16.3.2, lines 3206–3214. Partitions and the mixed witness in the
maximum principle. The least-piece disjointization follows the public
ActualSecondSignedDTwo.lean:8638–8666, here in the given complete Boolean
algebra without a poset presentation. -/
noncomputable section
namespace IU1632
universe u
variable {B X I : Type u} [CompleteBooleanAlgebra B]

/-- A name for an element of a ground set, with zero entries allowed. -/
structure Index (B X : Type u) [CompleteBooleanAlgebra B] where
  piece : X → B
  total : (⨆ x, piece x) = ⊤
  apart : ∀ ⦃x y⦄, x ≠ y → Disjoint (piece x) (piece y)

namespace Index

def agree (x y : Index B X) : B := ⨆ i, x.piece i ⊓ y.piece i

theorem agree_self (x : Index B X) : x.agree x = ⊤ := by
  simp only [agree, inf_idem, x.total]

theorem agree_symm (x y : Index B X) : x.agree y = y.agree x := by
  exact iSup_congr fun _ => inf_comm _ _

theorem agree_trans (x y z : Index B X) : x.agree y ⊓ y.agree z ≤ x.agree z := by
  unfold agree
  rw [iSup_inf_eq]
  refine iSup_le fun i => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun j => ?_
  by_cases e : i = j
  · subst j
    exact le_iSup_of_le i (inf_le_inf inf_le_left inf_le_right)
  · exact ((inf_le_inf inf_le_right inf_le_left).trans (y.apart e).le_bot).trans bot_le

/-- Disjoint pieces selecting a witnessing index below b. -/
theorem select [Nonempty I] (f : I → B) {b : B} (h : b ≤ ⨆ i, f i) :
    ∃ a : Index B I, ∀ i, b ⊓ a.piece i ≤ f i := by
  let g (i : I) := f i ⊔ bᶜ
  let s (i : I) := ⨆ j : {j // WellOrderingRel j i}, g j.1
  let d (i : I) := g i ⊓ (s i)ᶜ
  have below (i : I) : g i ≤ ⨆ j, d j := by
    refine WellOrderingRel.isWellOrder.wf.induction (C := fun i => g i ≤ ⨆ j, d j) i ?_
    intro k ih
    have hs : s k ≤ ⨆ j, d j := iSup_le fun j => ih j.1 j.2
    calc
      g k = g k ⊓ s k ⊔ d k := sup_inf_inf_compl.symm
      _ ≤ _ := sup_le (inf_le_right.trans hs) (le_iSup d k)
  have separate (i j : I) (hij : WellOrderingRel i j) : Disjoint (d i) (d j) := by
    have hi : g i ≤ s j := le_iSup (fun t : {t // WellOrderingRel t j} => g t.1) ⟨i, hij⟩
    exact disjoint_iff_inf_le.2
      ((inf_le_inf (inf_le_left.trans hi) inf_le_right).trans_eq inf_compl_eq_bot)
  have full : (⨆ j, d j) = ⊤ := by
    apply top_unique
    rw [← sup_compl_eq_top (x := b)]
    exact sup_le (h.trans (iSup_le fun i => le_sup_left.trans (below i)))
      (le_sup_right.trans (below (Classical.arbitrary I)))
  refine ⟨⟨d, full, ?_⟩, ?_⟩
  · intro i j hne
    rcases trichotomous_of WellOrderingRel i j with hij|hij|hij
    · exact separate i j hij
    · exact (hne hij).elim
    · exact (separate j i hij).symm
  · intro i
    change b ⊓ d i ≤ f i
    refine (inf_le_inf_left b (show d i ≤ g i from inf_le_left)).trans ?_
    simp only [g, inf_sup_left, inf_compl_eq_bot, sup_bot_eq, inf_le_right]

def mix (a : Index B I) (x : I → Index B X) : Index B X where
  piece j := ⨆ i, a.piece i ⊓ (x i).piece j
  total := by
    rw [iSup_comm]
    simp only [← inf_iSup_eq, Index.total, inf_top_eq]
  apart := by
    intro i j hij
    refine iSup_disjoint_iff.2 fun k => disjoint_iSup_iff.2 fun l => ?_
    by_cases e : k = l
    · subst l
      exact ((x k).apart hij).mono inf_le_right inf_le_right
    · exact (a.apart e).mono inf_le_left inf_le_left

theorem mix_at (a : Index B I) (x : I → Index B X) (i : I) :
    a.piece i ≤ (a.mix x).agree (x i) := by
  calc
    a.piece i = ⨆ j, a.piece i ⊓ (x i).piece j := by
      rw [← inf_iSup_eq, Index.total, inf_top_eq]
    _ ≤ _ := iSup_mono fun j => le_inf (le_iSup (fun k => a.piece k ⊓ (x k).piece j) i)
      inf_le_right

/-- Mixed witness attaining the existential Boolean value. -/
theorem maximum [Nonempty (Index B X)] (f : Index B X → B)
    (locality : ∀ x y, x.agree y ⊓ f y ≤ f x) :
    ∃ x, f x = ⨆ y, f y := by
  obtain ⟨a, ha⟩ := select f le_rfl
  refine ⟨a.mix id, le_antisymm (le_iSup f _) ?_⟩
  calc
    (⨆ y, f y) = ⨆ i, (⨆ y, f y) ⊓ a.piece i := by
      rw [← inf_iSup_eq, Index.total, inf_top_eq]
    _ ≤ _ := iSup_le fun i => (le_inf (inf_le_right.trans (a.mix_at id i)) (ha i)).trans
      (locality (a.mix id) i)

end Index
end IU1632

#print axioms IU1632.Index.maximum
