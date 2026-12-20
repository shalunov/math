module
public import SKColdCurrentSpinExpansion
public import Mathlib.Data.Finset.Powerset

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace SKCold.Current

def reds {k : ℕ} (c : Fin k → Parity) : Finset (Fin k) :=
  univ.filter fun i => c i=1

theorem red_count {k : ℕ} (c : Fin k → Parity) :
    (reds c).card = ∑ i : Fin k, (c i).val := by
  rw [reds,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases parity_cases (c i) with h|h
  · simp [h]
  · rw [h]
    rfl

def colorsOf {k : ℕ} (s : Finset (Fin k)) : Fin k → Parity :=
  fun i => if i∈s then 1 else 0

@[simp] theorem reds_colorsOf {k : ℕ} (s : Finset (Fin k)) : reds (colorsOf s)=s := by
  ext i
  by_cases hi : i∈s <;> simp [reds,colorsOf,hi]

@[simp] theorem colorsOf_reds {k : ℕ} (c : Fin k → Parity) : colorsOf (reds c)=c := by
  funext i
  rcases parity_cases (c i) with h|h <;> simp [colorsOf,reds,h]

def splitEquiv (k m : ℕ) :
    {c : Fin k → Parity // (∑ i : Fin k, (c i).val)=m} ≃
      {s : Finset (Fin k) // s∈(univ : Finset (Fin k)).powersetCard m} :=
  { toFun := fun c => ⟨reds c.val, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (red_count c.val).trans c.property⟩⟩
    invFun := fun s => ⟨colorsOf s.val, by
      rw [←red_count,reds_colorsOf]
      exact (Finset.mem_powersetCard.mp s.property).2⟩
    left_inv := fun c => Subtype.ext (colorsOf_reds c.val)
    right_inv := fun s => Subtype.ext (reds_colorsOf s.val) }

theorem orbitSplit_card (k m : ℕ) :
    Nat.card {c : Fin k → Parity // (∑ i : Fin k, (c i).val)=m} = Nat.choose k m := by
  rw [Nat.card_congr (splitEquiv k m)]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

def orbitSplitProduct {E : Type} (cap up : E → ℕ) :
    {c : Copies cap → Parity // ∀ e, orbitCurrent cap c e=up e} ≃
      (∀ e, {c : Fin (cap e) → Parity // (∑ i : Fin (cap e), (c i).val)=up e}) :=
  { toFun := fun c e => ⟨fun i => c.val ⟨e,i⟩, c.property e⟩
    invFun := fun c => ⟨fun i => (c i.1).val i.2, fun e => (c e).property⟩
    left_inv := fun _c => Subtype.ext (funext fun ⟨_e,_i⟩ => rfl)
    right_inv := fun _ => funext fun _ => Subtype.ext rfl }

/-- Independent orbit colors with specified upstairs counts have exactly the
product of binomial multiplicities, valid on the whole labeled multigraph. -/
theorem orbitSplitProduct_card {E : Type} [Fintype E] (cap up : E → ℕ) :
    Nat.card {c : Copies cap → Parity // ∀ e, orbitCurrent cap c e=up e} =
      ∏ e, Nat.choose (cap e) (up e) := by
  rw [Nat.card_congr (orbitSplitProduct cap up),Nat.card_pi]
  exact Finset.prod_congr rfl (fun e _ => orbitSplit_card (cap e) (up e))

end SKCold.Current
end

#print axioms SKCold.Current.orbitSplit_card
#print axioms SKCold.Current.orbitSplitProduct_card
