import Base
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Quot
import Mathlib.Data.Set.Finite.Basic

namespace RMatching
open Equiv
variable {I J D : Type*}

def orbitSetoid (H : Subgroup (Perm J)) (D : Type*) : Setoid (J → D) where
  r := Same H
  iseqv := ⟨same_refl H, fun h => same_symm h, fun h k => same_trans h k⟩

def restrictOld (H : Subgroup (Perm J)) (K : Set J) :
    fixAt H K →* Perm ↥(Kᶜ : Set J) where
  toFun h := h.val.subtypePerm (p := fun j => j ∈ Kᶜ) fun j => by
    have hf := (mem_fixAt.mp h.property).2
    change h.val j ∉ K ↔ j ∉ K
    apply not_congr
    exact ⟨fun hj => h.val.injective (hf _ hj) ▸ hj, fun hj => (hf _ hj).symm ▸ hj⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def induced (H : Subgroup (Perm J)) (K : Set J) := (restrictOld H K).range

variable {G : Subgroup (Perm I)} {H : Subgroup (Perm J)} {U : Set I} {K : Set J}

theorem same_induced {o o' : ↥(Kᶜ : Set J) → D} :
    Same (induced H K) o o' ↔ ∃ h : fixAt H K, ∀ j, o' (restrictOld H K h j) = o j := by
  constructor
  · rintro ⟨⟨σ, hσ⟩, he⟩
    obtain ⟨h, rfl⟩ := MonoidHom.mem_range.mp hσ
    exact ⟨h, he⟩
  · rintro ⟨h, he⟩
    exact ⟨⟨_, ⟨h, rfl⟩⟩, he⟩

variable [SemilatticeSup D] (b : J → D) (δ : U → K) (sur : Function.Surjective δ)
  (fin : ∀ j : K, {i : U | δ i = j}.Finite)

noncomputable def assemble (x : I → D) (o : ↥(Kᶜ : Set J) → D) (j : J) : D := by
  classical
  exact if hj : j ∈ K then b j ⊔ (fin ⟨j, hj⟩).toFinset.sup'
    ((fin ⟨j, hj⟩).toFinset_nonempty.mpr (sur ⟨j, hj⟩)) (fun i => x i.val)
  else o ⟨j, hj⟩

variable (hb : ∀ h : H, ∀ j, b (h.val j) = b j)
  (inv : ∀ g : G, ∀ i ∈ U, g.val i ∈ U)
  (eqv : ∀ g : G, ∃ h : fixAt H Kᶜ, ∀ i : U,
    (δ ⟨g.val i.val, inv g i.val i.property⟩).val = h.val (δ i).val)

include hb eqv in
theorem assemble_same {x y : I → D} (hx : Same G x y)
    {o p : ↥(Kᶜ : Set J) → D} (ho : Same (induced H K) o p) :
    Same H (assemble b δ sur fin x o) (assemble b δ sur fin y p) := by
  obtain ⟨g, hg⟩ := hx
  obtain ⟨h, he⟩ := eqv g
  obtain ⟨k, hk⟩ := same_induced.mp ho
  obtain ⟨hm, hf⟩ := mem_fixAt.mp h.property
  obtain ⟨km, kf⟩ := mem_fixAt.mp k.property
  refine ⟨⟨k.val * h.val, H.mul_mem km hm⟩, fun j => ?_⟩
  change assemble b δ sur fin y p (k.val (h.val j)) = _
  by_cases hj : j ∈ K
  · have ht : h.val j ∈ K := by
      obtain ⟨i, hi⟩ := sur ⟨j, hj⟩
      have e := he i
      rw [hi] at e
      exact e ▸ (δ ⟨g.val i.val, inv g i.val i.property⟩).property
    rw [kf _ ht]
    simp only [assemble, dite_eq_left ht, dite_eq_left hj, hb ⟨h.val, hm⟩ j]
    apply congrArg (b j ⊔ ·)
    apply eq_of_forall_ge_iff
    intro d
    let a : U → U := fun i => ⟨g.val i.val, inv g i.val i.property⟩
    have onto : Function.Surjective a := by
      intro i
      refine ⟨⟨(g⁻¹).val i.val, inv g⁻¹ i.val i.property⟩, Subtype.ext ?_⟩
      exact g.val.apply_symm_apply i.val
    simp only [Finset.sup'_le_iff, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [onto.forall]
    have ha (i : U) : δ (a i) = ⟨h.val j, ht⟩ ↔ δ i = ⟨j, hj⟩ := by
      rw [← Subtype.val_inj, ← Subtype.val_inj, show (δ (a i)).val = _ from he i]
      exact h.val.injective.eq_iff
    simp only [ha, show ∀ i, y (a i).val = x i.val from fun i => hg i.val]
  · have ht : k.val j ∉ K := (restrictOld H K k ⟨j, hj⟩).property
    rw [hf _ hj]
    simp only [assemble, dite_eq_right ht, dite_eq_right hj]
    exact hk ⟨j, hj⟩

include hb eqv in
noncomputable def insertOrbit :
    Quotient (orbitSetoid G D) → Quotient (orbitSetoid (induced H K) D) →
      Quotient (orbitSetoid H D) :=
  Quotient.map₂ (assemble b δ sur fin)
    (fun _ _ hx _ _ ho => assemble_same b δ sur fin hb inv eqv hx ho)

end RMatching
