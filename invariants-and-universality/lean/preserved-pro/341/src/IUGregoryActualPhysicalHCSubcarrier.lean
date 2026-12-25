import IUGregoryActualPhysicalHCReadingCore

open Set Function
open scoped Classical
universe u v w

namespace InvariantsUniversality.GregoryFragment

noncomputable def PhysicalHCReading.ofRawSubcarrier (e : ℕ ↪ HCUniverse.{0})
    (closed : ∀ i a, hcMem a (e i) → a∈range e) :
    PhysicalHCReading (A:=ℕ) (fun i j=>decide (hcMem (e i) (e j))) where
  raw := Function.Embedding.refl ℕ
  val := e
  raw_exact := by
    intro i j
    change decide (hcMem (e j) (e i))=true ↔ ∃ x, x=j ∧ hcMem (e x) (e i)
    rw [decide_eq_true_iff]
    exact ⟨fun h=>⟨j,rfl,h⟩,by rintro ⟨x,rfl,h⟩; exact h⟩
  physical_exact := by
    intro i x
    change hcMem x (e i) ↔ ∃ j, decide (hcMem (e j) (e i))=true ∧ e j=x
    constructor
    · intro h
      obtain ⟨j,rfl⟩ := closed i x h
      exact ⟨j,decide_eq_true h,rfl⟩
    · rintro ⟨j,h,rfl⟩
      exact of_decide_eq_true h

theorem rawHC_subcarrier_extensional (e : ℕ ↪ HCUniverse.{0})
    (closed : ∀ i a, hcMem a (e i) → a∈range e) (i j : ℕ)
    (eq : ∀ x, hcMem (e x) (e i) ↔ hcMem (e x) (e j)) : i=j := by
  apply e.injective
  apply HCUniverse.extensional
  intro x
  constructor
  · intro hx
    obtain ⟨a,rfl⟩ := closed i x hx
    exact (eq a).mp hx
  · intro hx
    obtain ⟨a,rfl⟩ := closed j x hx
    exact (eq a).mpr hx

end InvariantsUniversality.GregoryFragment
