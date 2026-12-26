import Test1645
import ExactTransfer1631

/-! Countable powers in the extension. The ground enumeration lists
sequences of arbitrary partitions. A sequence is encoded by the first
enumerated sequence agreeing with it, chosen locally on each Boolean piece.
Thus agreement on a condition, even below top, is preserved and reflected. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632
universe u

def SequenceCoding (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) : Prop :=
  ∃ E : (Color.{u} ℵ₀ → Val B κ) → Val B κ, ∀ p : B, ∀ x y,
    p ≤ (E x).agree (E y) ↔ ∀ n, p ≤ (x n).agree (y n)

def ReverseSequenceCoding (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) : Prop :=
  ∃ E : Val B κ → (Color.{u} ℵ₀ → Val B κ), ∀ p : B, ∀ x y,
    (∀ n, p ≤ (E x n).agree (E y n)) ↔ p ≤ x.agree y

variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

namespace Sequence
abbrev Stream (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) :=
  Color.{u} ℵ₀ → Val B κ

variable (D : Color κ ≃ Stream B κ)

def matchesAt (x : Stream B κ) (i : Color κ) : B :=
  ⨅ n, (x n).agree (D i n)

def priority (x : Stream B κ) (i : Color κ) : B :=
  matchesAt D x i ⊓ (⨆ j : Set.Iio i, matchesAt D x j.val)ᶜ

theorem priority_total (x : Stream B κ) : (⊤ : B) ≤ ⨆ i, priority D x i := by
  have below (i : Color κ) : matchesAt D x i ≤ ⨆ j, priority D x j := by
    refine wellFounded_lt.induction (C := fun k => matchesAt D x k ≤ ⨆ j, priority D x j)
      i ?_
    intro k ih
    let earlier := ⨆ j : Set.Iio k, matchesAt D x j.val
    have h : earlier ≤ ⨆ j, priority D x j := iSup_le fun j => ih j.val j.property
    calc
      _ = matchesAt D x k ⊓ earlier ⊔ priority D x k := sup_inf_inf_compl.symm
      _ ≤ _ := sup_le (inf_le_right.trans h) (le_iSup (priority D x) k)
  refine le_trans ?_ (below (D.symm x))
  simp only [matchesAt, D.apply_symm_apply, Index.agree_self, iInf_top, le_refl]

/-- On a condition where the streams coincide, an earlier chosen index
for one excludes a later chosen index for the other. -/
theorem excludes {p : B} {x y : Stream B κ} {i j : Color κ} (hij : i < j)
    (he : ∀ n, p ≤ (x n).agree (y n))
    (hx : p ≤ priority D x i) (hy : p ≤ priority D y j) : p ≤ ⊥ := by
  have hm : p ≤ matchesAt D y i := le_iInf fun n =>
    Test.trans ((he n).trans_eq (Index.agree_symm _ _))
      ((hx.trans inf_le_left).trans (iInf_le _ n))
  have hearly := hm.trans (le_iSup (fun l : Set.Iio j => matchesAt D y l.val) ⟨i,hij⟩)
  exact (le_inf hearly (hy.trans inf_le_right)).trans_eq inf_compl_eq_bot

theorem sound (E : Stream B κ → Val B κ)
    (hE : ∀ x i, (E x).piece i ≤ priority D x i) (p : B) (x y : Stream B κ) :
    p ≤ (E x).agree (E y) ↔ ∀ n, p ≤ (x n).agree (y n) := by
  constructor
  · intro h n
    refine h.trans (iSup_le fun i => ?_)
    have hx : (E x).piece i ≤ (x n).agree (D i n) :=
      ((hE x i).trans inf_le_left).trans (iInf_le _ n)
    have hy : (E y).piece i ≤ (y n).agree (D i n) :=
      ((hE y i).trans inf_le_left).trans (iInf_le _ n)
    exact Test.trans (inf_le_left.trans hx)
      (inf_le_right.trans (hy.trans_eq (Index.agree_symm _ _)))
  · intro he
    have split : p = ⨆ i, ⨆ j, (p ⊓ (E x).piece i) ⊓ (E y).piece j := by
      simp only [← inf_iSup_eq, Index.total, inf_top_eq]
    rw [split]
    refine iSup_le fun i => iSup_le fun j => ?_
    let q := (p ⊓ (E x).piece i) ⊓ (E y).piece j
    have hq : q ≤ p := inf_le_left.trans inf_le_left
    have hx : q ≤ priority D x i := (inf_le_left.trans inf_le_right).trans (hE x i)
    have hy : q ≤ priority D y j := inf_le_right.trans (hE y j)
    rcases lt_trichotomy i j with h | rfl | h
    · exact (excludes D h (fun n => hq.trans (he n)) hx hy).trans bot_le
    · exact le_iSup_of_le i (inf_le_inf inf_le_right le_rfl)
    · exact (excludes D h (fun n => (hq.trans (he n)).trans_eq (Index.agree_symm _ _))
        hy hx).trans bot_le

end Sequence

theorem sequenceCoding (hk : ℵ₀ ≤ κ) (count : #(Val B κ) = κ) (hp : κ ^ ℵ₀ = κ) :
    SequenceCoding B κ := by
  classical
  let _ : Nonempty (Color κ) := colorNonempty hk
  have size : #(Color κ) = #(Sequence.Stream B κ) := by
    simp only [Sequence.Stream, mk_arrow, lift_id, count, mk_ord_toType, hp]
  obtain ⟨D⟩ := Cardinal.eq.mp size
  choose E hE using fun x => Index.select (Sequence.priority D x) (Sequence.priority_total D x)
  simp only [top_inf_eq] at hE
  exact ⟨E, Sequence.sound D E hE⟩

theorem sequenceReverse (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) :
    ReverseSequenceCoding B κ :=
  ⟨fun x _ => x, fun _ _ _ => ⟨fun h => h (zeroColor le_rfl), fun h _ => h⟩⟩

end IU1645
end

#print axioms IU1645.Sequence.priority_total
#print axioms IU1645.Sequence.excludes
#print axioms IU1645.Sequence.sound
#print axioms IU1645.sequenceCoding
#print axioms IU1645.sequenceReverse
