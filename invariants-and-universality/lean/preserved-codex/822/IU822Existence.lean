import IU822Rows

namespace IU822Internal
open FirstOrder FirstOrder.Language Code
universe u
variable {M : Type u} [L.Structure M]

theorem zf_degreeOf (h : M ⊨ zf) {x : M} (hx : binary x) :
    ∃! d, degreeOf d x := by
  obtain ⟨B,hB⟩ := zf_binaryCarrier h
  have hd : (Set.univ : Set M).Definable₁ L {y | turingLe y x ∧ turingLe x y} :=
    parameters (M := M) (n := 1) (k := 1)
      (dand (dturingLe (Sum.inr 0 : Fin 1 ⊕ Fin 1) (Sum.inl 0 : Fin 1 ⊕ Fin 1)) (dturingLe (Sum.inl 0 : Fin 1 ⊕ Fin 1) (Sum.inr 0 : Fin 1 ⊕ Fin 1))) ![x]
  obtain ⟨d,hD⟩ := zf_separation h B hd
  have ho : degreeOf d x :=
    ⟨hx, fun y => (hD y).trans ⟨And.right, fun p => ⟨(hB y).mpr p.1.1, p⟩⟩⟩
  exact ⟨d,ho,fun _ hy => degreeOf.unique h hy ho⟩

theorem zf_degreeCarrier (h : M ⊨ zf) : ∃ D : M, ∀ d, mem d D ↔ degree d := by
  obtain ⟨B,hB⟩ := zf_binaryCarrier h
  obtain ⟨P,hP⟩ := zf_power h B
  have hd : (Set.univ : Set M).Definable₁ L {d | degree d} :=
    parameters (M := M) (n := 0) (k := 1) (ddegree (Sum.inr 0 : Fin 0 ⊕ Fin 1)) Fin.elim0
  obtain ⟨D,hD⟩ := zf_separation h P hd
  exact ⟨D, fun d => (hD d).trans ⟨And.right, fun a =>
    ⟨(hP d).mpr (fun x hx => (hB x).mpr (a.mem_binary hx)), a⟩⟩⟩

/-- The internal H required by equation inv:eq:degree-1. -/
theorem zf_coneTest (h : M ⊨ zf) (A : M) : ∃! H, coneTest A H := by
  obtain ⟨B,hB⟩ := zf_binaryCarrier h
  have hd : (Set.univ : Set M).Definable₁ L {r | coneRow A r} :=
    parameters (M := M) (n := 1) (k := 1) (dconeRow (Sum.inl 0 : Fin 1 ⊕ Fin 1) (Sum.inr 0 : Fin 1 ⊕ Fin 1)) ![A]
  obtain ⟨H,hH⟩ := zf_separation h B hd
  have hm : coneTest A H := fun r => (hH r).trans (and_congr (hB r) Iff.rfl)
  exact ⟨H,hm,fun J hJ => zf_extensionality h J H fun r => (hJ r).trans (hm r).symm⟩

theorem zf_goodDomain (h : M ⊨ zf) (A H c : M) : ∃! E, goodDomain A H c E := by
  obtain ⟨B,hB⟩ := zf_binaryCarrier h
  have hd : (Set.univ : Set M).Definable₁ L {r | good A H c r} :=
    parameters (M := M) (n := 3) (k := 1) (dgood (Sum.inl 0 : Fin 3 ⊕ Fin 1) (Sum.inl 1 : Fin 3 ⊕ Fin 1) (Sum.inl 2 : Fin 3 ⊕ Fin 1) (Sum.inr 0 : Fin 3 ⊕ Fin 1)) ![A,H,c]
  obtain ⟨E,hE⟩ := zf_separation h B hd
  have hm : goodDomain A H c E := fun r => (hE r).trans (and_congr (hB r) Iff.rfl)
  exact ⟨E,hm,fun J hJ => zf_extensionality h J E fun r => (hJ r).trans (hm r).symm⟩

/-- The payoff set supplied to AD is obtained by internal separation. -/
theorem zf_sectionPayoff (h : M ⊨ zf) (A r : M) :
    ∃ P : M, ∀ z, mem z P ↔ baire z ∧ sectionWin A r z := by
  obtain ⟨B,hB⟩ := zf_baireCarrier h
  have hd : (Set.univ : Set M).Definable₁ L {z | sectionWin A r z} :=
    parameters (M := M) (n := 2) (k := 1) (dsectionWin (Sum.inl 0 : Fin 2 ⊕ Fin 1) (Sum.inl 1 : Fin 2 ⊕ Fin 1) (Sum.inr 0 : Fin 2 ⊕ Fin 1)) ![A,r]
  obtain ⟨P,hP⟩ := zf_separation h B hd
  exact ⟨P,fun z => (hP z).trans (and_congr (hB z) Iff.rfl)⟩

theorem ad_sectionWinner (h : M ⊨ zf) (had : internalAD M) (A r : M) :
    ∃ s, winner A r s := by
  obtain ⟨P,hP⟩ := zf_sectionPayoff h A r
  obtain ⟨s,hs,w⟩ := had P (fun z hz => ((hP z).mp hz).1)
  refine ⟨s,hs,?_⟩
  rcases w with wi | wii
  · exact Or.inl fun z hz hf => ((hP z).mp (wi z hz hf)).2
  · exact Or.inr fun z hz hf hw => wii z hz hf ((hP z).mpr ⟨hz,hw⟩)

end IU822Internal
