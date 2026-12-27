import A21WeakJoin

open Set Filter MeasureTheory Function
open scoped ENNReal Topology
noncomputable section
namespace A21Weak

variable {X : Type*} [MeasurableSpace X]

/-- The inverse of a root follows from a left inverse g∘S and a right
inverse S∘g, where g is the inverse of the given square. -/
theorem aeSquare_has_automorphism_root {μ : Measure X} (T : AEPair μ)
    (h : AESquare μ T.f) :
    ∃ S : AEPair μ, (fun x => S.f (S.f x)) =ᵐ[μ] T.f := by
  obtain ⟨s,hs,hss⟩ := h
  let l := T.g ∘ s
  let r := s ∘ T.g
  have hl : MeasurePreserving l μ μ := T.mg.comp hs
  have hr : MeasurePreserving r μ μ := hs.comp T.mg
  have hl' : (fun x => l (s x)) =ᵐ[μ] id := by
    filter_upwards [hss,T.left] with x hx hy
    change s (s x) = T.f x at hx
    change T.g (T.f x) = x at hy
    change T.g (s (s x)) = x
    rw [hx,hy]
  have hr' : (fun x => s (r x)) =ᵐ[μ] id := by
    have hh := T.mg.quasiMeasurePreserving.ae hss
    filter_upwards [hh,T.right] with x hx hy
    change s (s (T.g x)) = T.f (T.g x) at hx
    change T.f (T.g x) = x at hy
    change s (s (T.g x)) = x
    rw [hx,hy]
  have hlr : l =ᵐ[μ] r := by
    have hh := hr.quasiMeasurePreserving.ae hl'
    filter_upwards [hh,hr'] with x hx hy
    change l (s (r x)) = r x at hx
    change s (r x) = x at hy
    simpa only [hy] using hx
  have hl'' : (fun x => s (l x)) =ᵐ[μ] id := by
    filter_upwards [hlr,hr'] with x hx hy
    change s (l x) = x
    change s (r x) = x at hy
    rw [hx,hy]
  exact ⟨⟨s,l,hs,hl,hl',hl''⟩,hss⟩

theorem aeSquare_iff_automorphism_root {μ : Measure X} (T : AEPair μ) :
    AESquare μ T.f ↔ ∃ S : AEPair μ, (fun x => S.f (S.f x)) =ᵐ[μ] T.f :=
  ⟨aeSquare_has_automorphism_root T,fun ⟨S,h⟩ => ⟨S.f,S.mf,h⟩⟩

end A21Weak

