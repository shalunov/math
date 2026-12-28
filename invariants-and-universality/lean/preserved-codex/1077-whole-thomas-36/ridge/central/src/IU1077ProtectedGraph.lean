import IU1077RecordTower
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable (q : ℕ → Inquiry)

theorem log_protected : (levels q).Protected (fun i => (q i).1) seedWords.ball := by
  have grow : Monotone (fun n => (pages q n).carry) :=
    monotone_nat_of_le_succ (fun _ _ h => Or.inl h)
  have cov (i : ℕ) : (levels q).tests (fun i => (q i).1) seedWords.ball i ⊆
      agenda q i (pages q i) := by
    intro x hx
    obtain ⟨j,hj,t⟩ := mem_iUnion₂.mp hx
    exact grow (Nat.succ_le_succ hj) (Or.inr t)
  rintro i _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ h
  exact (page_step q i).2.1 _ (cov i hu) _ (cov i hv) h

theorem log_infinite : Infinite (levels q).Limit :=
  (levels q).limit_infinite _ (log_protected q) (fun n => (pages q n).ready.infinite)

variable (onto : Surjective q)
include onto
theorem log_icc : icc (levels q).Limit := by
  apply (levels q).limit_icc _ (log_protected q) (fun n => (pages q n).ready.conjugates)
  intro x
  obtain ⟨n,e⟩ := onto (x,1,1,1)
  exact ⟨n,congrArg Prod.fst e⟩

theorem log_total (z : FreeCentre) :
    ∃ x ∈ _root_.commutator Seed, (x,z) ∈ (lastRecord q).K := by
  obtain ⟨i,e⟩ := onto (1,1,1,z)
  have h := (page_step q i).2.2.1
  rw [e] at h
  obtain ⟨x,hx,b⟩ := h
  exact ⟨x,hx,i+1,b⟩

theorem log_torsion (x : Seed) :
    ∃ i, IsOfFinOrder ((levels q).atStage i x) := by
  obtain ⟨i,e⟩ := onto (x,1,1,1)
  have h := (page_step q i).2.2.2.1
  rw [e] at h
  exact ⟨i+1,h⟩

theorem log_pair (x y s : Seed) :
    Commute ((levels q).toLimit y) ((levels q).toLimit x) ∨
    ∃ u ∈ closure ({x,y} : Set Seed), (levels q).toLimit u = (levels q).toLimit s := by
  obtain ⟨i,e⟩ := onto (x,y,s,1)
  have h := (page_step q i).2.2.2.2
  rw [e] at h
  rcases h with h|⟨u,hu,k⟩
  · exact .inl (h.map ((levels q).finish (i+1)))
  exact .inr ⟨u,hu,congrArg ((levels q).finish (i+1)) k⟩

end
end IU1077.Cap.Filling
