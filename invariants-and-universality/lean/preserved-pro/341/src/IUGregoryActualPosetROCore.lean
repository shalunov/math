import Mathlib.Order.Heyting.Regular
import Mathlib.Order.UpperLower.CompleteLattice
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Tactic.Push

universe u v

namespace EastonGround
open Order Set
def regularize {P : Type u} [Preorder P] (U : P → Prop) (p : P) : Prop :=
  ∀ r ≤ p, ∃ s ≤ r, U s

theorem regularize_down {P : Type u} [Preorder P] {U : P → Prop}
    {p q : P} (hqp : q ≤ p) (hp : regularize U p) : regularize U q :=
  fun r hr => hp r (hr.trans hqp)


end EastonGround

namespace EastonGround
open Set Order
variable (P : Type u) [Preorder P]

abbrev PosetRO := Heyting.Regular (LowerSet P)

instance : CompleteBooleanAlgebra (PosetRO P) :=
  { (inferInstance : BooleanAlgebra (PosetRO P)),
    (Heyting.Regular.gi (α := LowerSet P)).liftCompleteLattice with }

def principalDown (p : P) : LowerSet P :=
  ⟨Iic p, fun _ _ h h' => h.trans h'⟩

variable {P}
theorem lower_mem_hnot (U : LowerSet P) (p : P) :
    p ∈ (Uᶜ : LowerSet P) ↔ ∀ q ≤ p, q ∉ U := by
  constructor
  · intro hp q hq hU
    have hd : Disjoint U Uᶜ := disjoint_compl_right
    have hh : q ∈ U ⊓ Uᶜ := ⟨hU,(Uᶜ).lower hq hp⟩
    exact (disjoint_iff_inf_le.1 hd hh).elim
  · intro h
    have hd : Disjoint (principalDown P p) U := by
      rw [disjoint_iff_inf_le]
      intro q hq
      exact (h q hq.1 hq.2).elim
    exact (le_compl_iff_disjoint_right.2 hd) (show p ∈ principalDown P p from le_rfl)

theorem lower_mem_double (U : LowerSet P) (p : P) :
    p ∈ (Uᶜᶜ : LowerSet P) ↔ regularize (fun q => q ∈ U) p := by
  classical
  rw [lower_mem_hnot]
  simp only [lower_mem_hnot,regularize]
  push Not
  rfl

def roSet (B : PosetRO P) : Set P := ((B : LowerSet P) : Set P)

def condition (p : P) : PosetRO P :=
  Heyting.Regular.toRegular (principalDown P p)

theorem condition_le_iff (p : P) (B : PosetRO P) : condition p ≤ B ↔ p ∈ roSet B := by
  change Heyting.Regular.toRegular (principalDown P p) ≤ B ↔ p ∈ roSet B
  rw [Heyting.Regular.gi.gc]
  exact ⟨fun h => h (show p ∈ principalDown P p from le_rfl),
    fun h _ hq => (B : LowerSet P).lower hq h⟩

theorem regularize_roSet (B : PosetRO P) (p : P) :
    regularize (fun q => q ∈ roSet B) p ↔ p ∈ roSet B := by
  change (regularize (fun q => q ∈ (B : LowerSet P)) p ↔ p ∈ (B : LowerSet P))
  refine (lower_mem_double _ _).symm.trans ?_
  exact Iff.of_eq (congrArg (fun U : LowerSet P => p ∈ U) B.property)

theorem roSet_bot (p : P) : p ∉ roSet (⊥ : PosetRO P) := by
  intro h
  exact h.elim

theorem roSet_top (p : P) : p ∈ roSet (⊤ : PosetRO P) := by
  trivial

theorem roSet_inf (A B : PosetRO P) (p : P) :
    p ∈ roSet (A ⊓ B) ↔ p ∈ roSet A ∧ p ∈ roSet B := by
  exact Iff.rfl

theorem roSet_iSup {I : Type u} (B : I → PosetRO P) (p : P) :
    p ∈ roSet (⨆ i, B i) ↔ regularize (fun q => ∃ i, q ∈ roSet (B i)) p := by
  have hs : (⨆ i, B i) = Heyting.Regular.toRegular (⨆ i, ((B i : PosetRO P) : LowerSet P)) := by
    apply le_antisymm
    · apply iSup_le
      intro i
      simpa only [Heyting.Regular.toRegular_coe] using
        Heyting.Regular.toRegular.monotone (le_iSup (fun j => ((B j : PosetRO P) : LowerSet P)) i)
    · exact ((Heyting.Regular.gi (α := LowerSet P)).gc _ _).2 (iSup_le fun i => Heyting.Regular.coe_le_coe.2 (le_iSup B i))
  rw [hs]
  apply (lower_mem_double _ _).trans
  simp only [roSet,SetLike.mem_coe,LowerSet.mem_iSup_iff]

theorem roSet_iInf {I : Type u} (B : I → PosetRO P) (p : P) :
    p ∈ roSet (⨅ i, B i) ↔ ∀ i, p ∈ roSet (B i) := by
  simp only [← condition_le_iff,le_iInf_iff]


def regularOpenOfLower (U : Set P) (hU : IsLowerSet U) : PosetRO P :=
  Heyting.Regular.toRegular ⟨U,hU⟩

theorem mem_regularOpenOfLower (U : Set P) (hU : IsLowerSet U) (p : P) :
    p ∈ roSet (regularOpenOfLower U hU) ↔ regularize (fun q => q ∈ U) p :=
  lower_mem_double ⟨U,hU⟩ p

theorem eq_top_of_all_roSet (B : PosetRO P) (h : ∀ p, p ∈ roSet B) : B = ⊤ :=
  le_antisymm le_top (fun p _ => h p)

end EastonGround

namespace EastonGround
open Set Order
variable {P : Type u} [Preorder P]

/-- The indexing universe of a Boolean existential can contain all
well-founded names. This is not a bounded list of syntactic witnesses. -/
theorem roSet_iSup_any {I : Type v} (D : I → PosetRO P) (p : P) :
    p ∈ roSet (⨆ i, D i) ↔ regularize (fun q => ∃ i, q ∈ roSet (D i)) p := by
  have hs : (⨆ i, D i) = Heyting.Regular.toRegular (⨆ i, ((D i : PosetRO P) : LowerSet P)) := by
    apply le_antisymm
    · apply iSup_le
      intro i
      simpa only [Heyting.Regular.toRegular_coe] using
        Heyting.Regular.toRegular.monotone (le_iSup (fun j => ((D j : PosetRO P) : LowerSet P)) i)
    · exact ((Heyting.Regular.gi (α := LowerSet P)).gc _ _).2
        (iSup_le fun i => Heyting.Regular.coe_le_coe.2 (le_iSup D i))
  rw [hs]
  apply (lower_mem_double _ _).trans
  simp only [roSet,SetLike.mem_coe,LowerSet.mem_iSup_iff]

theorem condition_mono {p q : P} (h : q ≤ p) : condition q ≤ condition p :=
  (condition_le_iff _ _).2 ((lower_mem_double _ _).2
    (fun r hr => ⟨r,le_rfl,hr.trans h⟩))

theorem condition_choose {I : Type v} {D : I → PosetRO P} {p : P}
    (h : condition p ≤ ⨆ i, D i) : ∃ q ≤ p, ∃ i, condition q ≤ D i := by
  obtain ⟨q,hq,i,hi⟩ := (roSet_iSup_any _ _).1 ((condition_le_iff _ _).1 h) p le_rfl
  exact ⟨q,hq,i,(condition_le_iff _ _).2 hi⟩

end EastonGround
