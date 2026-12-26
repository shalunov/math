import Dense1633

/-! Truncation and lifting. Every condition lives at a finite stage.
Every refinement of its restriction amalgamates with its entire tail.
An earlier witness stays present on restriction. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1633
open Cardinal IU1631
universe u
variable {I : Type u} {κ : Cardinal.{u}} {F : (I → Color κ) → Color κ}
  {e : Color κ → Option (Record I κ)}

namespace Record

def cut (p : Record I κ) (n : ℕ) : Record I κ :=
  ⟨p.bits, p.pos.filter (fun a => a.1 < n), p.neg.filter (fun a => a.1 < n)⟩

theorem cut_before (p : Record I κ) (n : ℕ) : (p.cut n).Before n :=
  ⟨fun _ h => (Finset.mem_filter.mp h).2, fun _ h => (Finset.mem_filter.mp h).2⟩

theorem le_cut (p : Record I κ) (n : ℕ) : p ≤ p.cut n :=
  ⟨Finset.Subset.refl _, Finset.filter_subset _ _, Finset.filter_subset _ _⟩

theorem cut_le {p q : Record I κ} {n k : ℕ} (h : p ≤ q) (hq : q.Before k) (hk : k ≤ n) :
    p.cut n ≤ q :=
  ⟨h.1, fun _ ha => Finset.mem_filter.mpr ⟨h.2.1 ha,(hq.1 _ ha).trans_le hk⟩,
    fun _ ha => Finset.mem_filter.mpr ⟨h.2.2 ha,(hq.2 _ ha).trans_le hk⟩⟩

end Record

namespace Cond
def cut (p : Cond F e) (n : ℕ) : Cond F e where
  data := p.data.cut n
  func := p.func
  past := by
    intro k m t h
    obtain ⟨ht,hk⟩ := Finset.mem_filter.mp h
    obtain ⟨r,he,hr,hl⟩ := p.past _ _ _ ht
    exact ⟨r,he,hr, Record.cut_le hl hr (Nat.le_of_lt hk)⟩
  apart := fun _ _ _ _ ht hc =>
    p.apart _ _ _ _ (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp hc).1

theorem contains_cut {p : Cond F e} {n : ℕ} {a : Color κ}
    (h : Contains e p.data n a) : Contains e (p.cut n).data n a := by
  obtain ⟨r,he,hr,hl⟩ := h
  exact ⟨r,he,hr,Record.cut_le hl hr le_rfl⟩

theorem lift_stage (p q : Cond F e) (n : ℕ) (hq : q.data.Before n) (he : q ≤ p.cut n) :
    ∃ r, r ≤ p ∧ r ≤ q := by
  classical
  let d : Record I κ := ⟨q.data.bits, p.data.pos ∪ q.data.pos, p.data.neg ∪ q.data.neg⟩
  have h₁ : d ≤ p.data := ⟨(more he).1,Finset.subset_union_left,Finset.subset_union_left⟩
  have h₂ : d ≤ q.data := ⟨Finset.Subset.refl _,Finset.subset_union_right,Finset.subset_union_right⟩
  refine ⟨⟨d,q.func,?_,?_⟩,h₁,h₂⟩
  · intro k m t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact (p.past k m t ht).mono h₁
    · exact (q.past k m t ht).mono h₂
  · intro k m t c ht hc
    rcases Finset.mem_union.mp ht with ht | ht <;> rcases Finset.mem_union.mp hc with hc | hc
    · exact (p.apart k m t c ht hc).mono h₁.1
    · exact q.apart k m t c ((more he).2.2 (Finset.mem_filter.mpr ⟨ht,hq.1 _ hc⟩)) hc
    · exact q.apart k m t c ht ((more he).2.1 (Finset.mem_filter.mpr ⟨hc,hq.2 _ ht⟩))
    · exact q.apart k m t c ht hc

end Cond
end IU1633
