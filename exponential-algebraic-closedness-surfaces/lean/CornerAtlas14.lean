module
public import CornerJet14
public import Cylinder14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo.Corner14
open Uniform.Product14

/-- Positive, onto on the actual open cube, including both coordinates at once. -/
theorem power_cube_onto {d : ℕ} (hd : 0 < d) {u : Space 2} (hu : cube u) :
    ∃ v : Space 2, cube v ∧ (fun j => v j ^ d) = u := by
  choose v hv he using fun j => power_onto hd (hu j)
  exact ⟨v,hv,funext he⟩

/-- Finite sign-controlled smooth rectangles suffice with unchanged chart
    count. This does not assert existence of the rectangles for an arbitrary
    implicit surface. The derivative constant is uniform before the surface. -/
theorem cover_of_profiles (n r : ℕ) (hr : 0 < r) (B : ℝ) :
    ∃ C : ℕ, ∀ {K : ℕ} (Z : Set (Space n))
      (P : Fin K → Fin n → ℕ → ℕ → ℝ → ℝ → ℝ),
    (∀ i j, MixedProfile r B (P i j)) → (∀ i j, Joint r (P i j)) →
    (∀ i j x, x ∈ Ioo (0:ℝ) 1 → ∀ y ∈ Ioo (0:ℝ) 1, |P i j 0 0 x y| ≤ 1) →
    (∀ z ∈ Z, ∃ (i : Fin K) (u : Space 2), cube u ∧ (fun j => P i j 0 0 (u 0) (u 1)) = z) →
    cover 2 r K C Z := by
  obtain ⟨C,hC⟩ := power_jet r hr B
  refine ⟨C,?_⟩
  intro K Z P hp hj h0 hc
  refine ⟨fun i u j => P i j 0 0 (u 0 ^ (2*r)) (u 1 ^ (2*r)),
    fun i j => hC (P i j) (hp i j) (hj i j) (h0 i j),?_⟩
  intro z hz
  obtain ⟨i,u,hu,rfl⟩ := hc z hz
  obtain ⟨v,hv,e⟩ := power_cube_onto (d := 2*r) (by omega) hu
  refine ⟨i,v,hv,?_⟩
  funext j
  rw [←e]
end EAC.ResultI.Count.HP.Geo.Corner14
end
