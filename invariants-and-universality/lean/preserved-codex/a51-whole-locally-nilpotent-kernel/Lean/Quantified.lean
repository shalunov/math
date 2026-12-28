module

public import Internal

/-!
Discharge both coordinate systems from the internal theorem, keeping
the small group fixed and enlarging the ambient group only after the
tests are known.
-/
@[expose] public section
noncomputable section
namespace Weiss
open Classical Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] {K : Subgroup G} {F : Set G}

def LocallyNilpotent (K : Subgroup G) : Prop :=
  ∀ H : Subgroup G, H ≤ K → H.FG → Group.IsNilpotent H

theorem fgOfFinite (h : F.Finite) : (Subgroup.closure F).FG :=
  (Subgroup.fg_iff _).mpr ⟨F,rfl,h⟩

theorem LocallyNilpotent.finite (nil : LocallyNilpotent K)
    (h : F.Finite) (u : F ⊆ (K : Set G)) : Group.IsNilpotent (Subgroup.closure F) :=
  nil _ ((Subgroup.closure_le _).mpr u) (fgOfFinite h)

namespace Box

theorem quantified [MeasurableSpace X] [StandardBorelSpace X] [Countable G]
    (ha : BorelAction G X) (nil : LocallyNilpotent K) (hf : F.Finite) (fk : F ⊆ (K : Set G)) :
    ∃ q : ℕ, ∀ S : Set G, S.Finite → S ⊆ (Subgroup.closure F : Set G) →
      ∀ V : Set G, V.Finite → V ⊆ (K : Set G) →
      ∃ e : ℕ, ∀ r : ℕ, 2 ≤ r → ∀ {L T : Set G}, Test L → Test T → L ⊆ S^r → T ⊆ V^r →
        ∃ W : Fin q → Set X, Barrier L T (r^e) univ W := by
  have := nil.finite hf fk
  obtain ⟨h,ν,hν,read⟩ := coordinates _ (fgOfFinite hf)
  refine ⟨3*h+1,?_⟩
  intro S hs sf V hv vk
  have fin := hf.union hv
  have := nil.finite fin (union_subset fk vk)
  obtain ⟨d,m,hm,_⟩ := coordinates _ (fgOfFinite fin)
  have le : ν.image ≤ m.image := by rw [hν,hm]; exact Subgroup.closure_mono subset_union_left
  obtain ⟨f,p,eq⟩ := read d m le
  have u : S ⊆ (ν.image : Set G) := by rwa [hν]
  have v : V ⊆ (m.image : Set G) := by
    rw [hm]
    exact subset_union_right.trans Subgroup.subset_closure
  exact internal m ν ha p eq hs u (u.trans le) hv v

end Box
end Weiss
