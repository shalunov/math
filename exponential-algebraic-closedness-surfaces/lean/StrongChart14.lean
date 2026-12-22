module
public import JetFaithful14
public import HornJet14
public import PolynomialGraph14
public import TensorSurface14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo
open Uniform.SurfaceSigns

theorem StrongJetBound.actual {p r B : ℕ} {f : Space p → ℝ} (h : StrongJetBound r B f)
    (w : List (Fin p)) (hw : ∀ i, orderOf w i ≤ r) {u : Space p} (hu : cube u) :
    |Uniform.SurfaceSigns.mixed f w u| ≤ B := by
  obtain ⟨_,D,hd,he,hb⟩ := h
  rw [← he,hd.mixed_eq w hw hu]
  exact hb _ hw _ hu

theorem square_poly_strong (d r : ℕ) : ∃ C : ℕ, ∀ c : Fin d → Fin d → ℝ,
    (∀ u : Space 2, cube u → |polyHeight c (u 0) (u 1)| ≤ 1) →
    StrongJetBound r C (fun u : Space 2 => polyHeight c (u 0) (u 1)) := by
  obtain ⟨C,h⟩ := square_poly_jet d (r+1)
  exact ⟨C, fun c hc => strong_jet_of_higher (h c hc) (by omega)⟩

theorem Corner14.strong_corner_jet (r : ℕ) (B : ℝ) :
    ∃ C : ℕ, ∀ P : ℕ → ℕ → ℝ → ℝ → ℝ, MixedProfile (r+1) B P → Joint (r+1) P →
    (∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, |P 0 0 x y| ≤ 1) →
    StrongJetBound r C (fun u : Space 2 => P 0 0 (u 0^(2*(r+1))) (u 1^(2*(r+1)))) := by
  obtain ⟨C,h⟩ := power_jet (r+1) (by omega) B
  exact ⟨C,fun P hp hj hv => strong_jet_of_higher (h P hp hj hv) (by omega)⟩

theorem Corner14.Horn.strong_horn_jet (r : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℕ, ∀ P : ℕ → ℕ → ℝ → ℝ → ℝ, WedgeProfile (2*(r+1)) B P → smoothWedge (2*(r+1)) P →
    (∀ x ∈ Ioo (0:ℝ) 1, ∀ y, 0 < y → 2*y ≤ x → |P 0 0 x y| ≤ 1) →
    StrongJetBound r C (fun u : Space 2 => P 0 0 (u 0^(r+1)) (horn (r+1) (u 0) (u 1))) := by
  obtain ⟨C,h⟩ := horn_jet (r+1) (by omega) B hB
  exact ⟨C,fun P hp hj hv => strong_jet_of_higher (h P hp hj hv) (by omega)⟩

end EAC.ResultI.Count.HP.Geo
namespace EAC.ResultI.Count.HP.Uniform.Product14
open Geo
def StrongCover {n : ℕ} (p r K B : ℕ) (X : Set (Space n)) :=
  ∃ g : Fin K → Space p → Space n,
    (∀ i j, StrongJetBound r B (fun u => g i u j)) ∧
    ∀ z ∈ X, ∃ i t, cube t ∧ g i t = z

theorem strong_cover_higher {n p r K B s : ℕ} {X : Set (Space n)}
    (h : cover p s K B X) (hrs : r < s) : StrongCover p r K B X := by
  obtain ⟨g,hg,hc⟩ := h
  exact ⟨g,fun i j => strong_jet_of_higher (hg i j) hrs,hc⟩

theorem strong_polynomial_graph_gate {I : Type} (d r : ℕ) :
    ∃ C : ℕ, ∀ (g : (I → ℝ) → Space 2 → ℝ),
      (∀ x, ∃ c : Fin d → Fin d → ℝ, ∀ u, inBox u → g x u = polyHeight c (u 0) (u 1)) →
      (∀ x u, inBox u → |g x u| ≤ 1) →
      ∀ x, StrongCover 2 r 9 C (SurfaceCount.clippedGraph g x) := by
  obtain ⟨C,h⟩ := SurfaceCount.polynomial_graph_gate (I := I) d (r+1)
  exact ⟨C,fun g hp hv x => strong_cover_higher (h g hp hv x) (by omega)⟩

theorem strong_tensor_surfaces (n r : ℕ) {A B S : Set (Set (Space n))}
    (ha : Family false A) (da : ∀ X ∈ A, DimLE 1 X) (ba : ∀ X ∈ A, ∀ x ∈ X, inBox x)
    (hb : Family false B) (db : ∀ Y ∈ B, DimLE 1 Y) (bb : ∀ Y ∈ B, ∀ y ∈ Y, inBox y)
    (hs : ∀ Z ∈ S, ∃ X ∈ A, ∃ Y ∈ B, Z ⊆ tensorImage X Y) :
    ∃ K C : ℕ, ∀ Z ∈ S, StrongCover 2 r K C Z := by
  obtain ⟨K,C,h⟩ := semialgebraic_tensor_surfaces (r := r+1) (by omega) ha da ba hb db bb hs
  exact ⟨K,C,fun Z hZ => strong_cover_higher (h Z hZ) (by omega)⟩

end EAC.ResultI.Count.HP.Uniform.Product14
end
