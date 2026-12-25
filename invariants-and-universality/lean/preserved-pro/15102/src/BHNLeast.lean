import BBorel
import Mathlib.Data.Finset.Sort

/-!
Finite tuples of real block labels. A shortest support has a unique
increasing enumeration. Once that support is fixed, use the least
natural-number name of the element on it.
-/
namespace Blocks.Names
open scoped Classical

abbrev Tuple (m : ℕ) := Fin m → ℝ
abbrev Cover (Q : Type) := ∀ m : ℕ, Tuple m → ℕ → Q

variable {Q : Type} (c : Cover Q)

def Inter : Prop := ∀ x m v j l w h,
  c m v j = x → c l w h = x →
    ∃ r u a, c r u a = x ∧ Set.range u ⊆ Set.range v ∩ Set.range w

def Recode : Prop := ∀ m v j l w, Set.range v ⊆ Set.range w →
    ∃ i, c m v j = c l w i

def Normal (m : ℕ) (v : Tuple m) (j : ℕ) : Prop :=
  StrictMono v ∧ (∀ l, l < m → ∀ a : Fin l → Fin m, ∀ i, c m v j ≠ c l (v ∘ a) i) ∧
  ∀ i, i < j → c m v j ≠ c m v i

theorem sort_tuple {m : ℕ} (v : Tuple m) :
    ∃ l, l ≤ m ∧ ∃ w : Tuple l, StrictMono w ∧ Set.range w = Set.range v := by
  let s := Finset.univ.image v
  have h : s.card ≤ m := Finset.card_image_le.trans (by simp)
  exact ⟨s.card,h,s.orderEmbOfFin rfl,(s.orderEmbOfFin rfl).strictMono,
    (s.range_orderEmbOfFin rfl).trans (by simp [s])⟩

theorem exists_normal (onto : ∀ x, ∃ m v j, c m v j = x) (rc : Recode c) (x : Q) :
    ∃ m v j, Normal c m v j ∧ c m v j = x := by
  let m := Nat.find (onto x)
  obtain ⟨v,j,hv⟩ := (show ∃ v j, c m v j = x from Nat.find_spec (onto x))
  obtain ⟨l,hl,w,hw,eq⟩ := sort_tuple v
  obtain ⟨i,hi⟩ := rc m v j l w eq.ge
  have a : ∃ i, c l w i = x := ⟨i,hi.symm.trans hv⟩
  have hw' : c l w (Nat.find a) = x := Nat.find_spec a
  refine ⟨l,w,Nat.find a,⟨hw,?_,?_⟩,hw'⟩
  · intro r hr t k e
    exact Nat.find_min (onto x) (hr.trans_le hl) ⟨_,k,e.symm.trans hw'⟩
  · intro r hr e
    exact Nat.find_min a hr (e.symm.trans hw')

theorem card_range {m : ℕ} {v : Tuple m} (h : StrictMono v) :
    (Finset.univ.image v).card = m := by
  rw [Finset.card_image_of_injective _ h.injective, Finset.card_univ, Fintype.card_fin]

theorem least (hin : Inter c) (rc : Recode c) {m l : ℕ} {v : Tuple m} {j : ℕ}
    (hv : Normal c m v j) {w : Tuple l} {i : ℕ} (e : c m v j = c l w i) :
    Set.range v ⊆ Set.range w := by
  obtain ⟨r,u,a,hu,hsub⟩ := hin _ m v j l w i rfl e.symm
  obtain ⟨s,_,t,ht,eq⟩ := sort_tuple u
  obtain ⟨b,hb⟩ := rc r u a s t eq.ge
  have sub : Set.range t ⊆ Set.range v := eq.le.trans (hsub.trans Set.inter_subset_left)
  obtain ⟨f,hf⟩ := Set.range_subset_range_iff_exists_comp.mp sub
  have hlt : ¬s < m := fun h => hv.2.1 s h f b (by rw [← hf,← hb,hu])
  have le : Set.range v ⊆ Set.range t := by
    by_contra notsub
    have h : Finset.univ.image t ⊂ Finset.univ.image v := by
      rw [← Finset.coe_ssubset]
      simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using
        (show Set.range t ⊂ Set.range v from ⟨sub,notsub⟩)
    apply hlt
    rw [← card_range ht, ← card_range hv.1]
    exact Finset.card_lt_card h
  exact le.trans (eq.le.trans (hsub.trans Set.inter_subset_right))

theorem unique {C : Type} (pack : ∀ m, Tuple m → ℕ → C)
    (hin : Inter c) (rc : Recode c) {m l : ℕ} {v : Tuple m} {j : ℕ}
    (hv : Normal c m v j) {w : Tuple l} {i : ℕ} (hw : Normal c l w i)
    (e : c m v j = c l w i) : pack m v j = pack l w i := by
  have hr := Set.Subset.antisymm (least c hin rc hv e) (least c hin rc hw e.symm)
  have ht : Finset.univ.image v = Finset.univ.image w := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using hr
  have hml : m = l :=
    (card_range hv.1).symm.trans ((congrArg Finset.card ht).trans (card_range hw.1))
  subst l
  have hvw := (hv.1.range_inj_of_wellFoundedLT hw.1).mp hr
  subst w
  have hji : j = i := le_antisymm (le_of_not_gt (fun h => hv.2.2 i h e))
    (le_of_not_gt (fun h => hw.2.2 j h e.symm))
  rw [hji]

end Blocks.Names
