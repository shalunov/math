module

public import CountedAddressAndLift

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

/-- Any nonempty family of small choices is directed through the union
when its size is at most every coordinate budget. In particular no
nontrivial finite minimum can occur for the product used here. -/
theorem independent_menu_cover_to_one {I : Type u} {X : I → Type u} {b : I → Cardinal.{u}}
    {q : Cardinal.{u}} (hb : ∀ i, ℵ₀ ≤ b i) (hq : ∀ i, q ≤ b i)
    (h : IndependentMenuCover X b q) : IndependentMenuCover X b 1 := by
  classical
  obtain ⟨A,hA,hC⟩ := h
  let U : IndependentMenu X b := fun i =>
    ⟨⋃ a : A, (a.val i).val,
      ((Cardinal.mk_iUnion_le _).trans
        (mul_le_mul' (hA.trans (hq i)) (ciSup_le' fun a => (a.val i).property))).trans_eq
          (Cardinal.mul_eq_self (hb i))⟩
  refine ⟨{U},(Cardinal.mk_singleton U).le,fun s => ⟨U,Set.mem_singleton _,?_⟩⟩
  obtain ⟨t,ht,h⟩ := hC s
  exact fun i x hx => Set.mem_iUnion.mpr ⟨⟨t,ht⟩,h i hx⟩

theorem independent_menu_cover_one_le {I : Type u} {X : I → Type u} {b : I → Cardinal.{u}}
    {q : Cardinal.{u}} (h : IndependentMenuCover X b q) : 1 ≤ q := by
  obtain ⟨A,hA,hC⟩ := h
  let E : IndependentMenu X b := fun _ => ⟨∅,by simp⟩
  obtain ⟨a,ha,_⟩ := hC E
  exact (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨a,ha⟩⟩)).trans hA

def CountedCappedFamily.widen {κ c q : Cardinal.{u}} (H : CountedCappedFamily κ c)
    (h : c ≤ q) : CountedCappedFamily κ q :=
  ⟨H.Index,H.count.trans h,H.Carrier,H.graph,H.size,H.degree⟩

/-- Exactly q hosts per fixed ordinary tuple, even for finite q, on the
general m_b<κ tail. This is the two-thinning upper bound with the actual
product budget, not the looser square bound. -/
theorem fixed_ordinary_tuple_exact_small_power_upper
    (α : Ordinal.{u}) (θ k p q : Cardinal.{u}) (hκ : (ℵ_ α).IsSingular)
    (hθ : ℵ₀ + α.card ≤ θ) (hθk : θ < k) (hk : k < ℵ_ α) (hkp : k = Order.succ p)
    (hSmall : ∀ j : SuccessorEntry (ℵ_ α) k, (entryScale j) ^ θ < ℵ_ α)
    (hBudget : IndependentMenuCover
      (fun j : SuccessorEntry (ℵ_ α) k => ((entryScale j) ^ θ).ord.ToType) entryScale q)
    (U : ∀ i : SuccessorEntry (ℵ_ α) k, SimpleGraph (entryScale i).ord.ToType) :
    ∃ E : CountedCappedFamily (ℵ_ α) q,
      ∀ (V : Type u) (G : SimpleGraph V) (hV : Cardinal.mk V ≤ ℵ_ α)
        (_hd : ∀ x, valency G x < ℵ_ α)
        (_coord : ∀ i, G.induce (filteredLevel (graphEnumeration G (ℵ_ α) hV) (entryScale i)) ↪g U i),
        E.Covers G := by
  by_cases hq : ℵ₀ ≤ q
  · obtain ⟨E,hE⟩ := fixed_ordinary_tuple_small_power_upper α θ k p q hκ hθ hθk hk hkp hSmall hBudget U
    exact ⟨E.widen (Cardinal.mul_eq_self hq).le,hE⟩
  · have hω : ℵ₀ ≤ θ := (le_self_add : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ + α.card).trans hθ
    have hb (i : SuccessorEntry (ℵ_ α) k) : ℵ₀ ≤ entryScale i :=
      hω.trans (hθk.le.trans i.property.1)
    have h1 := independent_menu_cover_to_one hb
      (fun i => (le_of_not_ge hq).trans (hb i)) hBudget
    obtain ⟨E,hE⟩ := fixed_ordinary_tuple_small_power_upper α θ k p 1 hκ hθ hθk hk hkp hSmall h1 U
    exact ⟨E.widen ((by simp : (1 : Cardinal.{u}) * 1 = 1).trans_le
      (independent_menu_cover_one_le hBudget)),hE⟩

end

#print axioms fixed_ordinary_tuple_exact_small_power_upper
end IU.ValencyUpper

