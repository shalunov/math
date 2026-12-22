module
public import PivotCover14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.VectorPivot14
open Geo SurfaceCount SurfaceSigns Product14 Generic14 Trace14 Capture14
variable {I : Type} [Fintype I] {n r : ℕ}
def steep (F : (I → ℝ) → Set (Space 2)) (f : Map I n) (j : Fin n) (N : ℕ) (x : I → ℝ) :=
  {v ∈ F x | v ∈ regular f N x ∧ v ∈ dominant f j x ∧ 1 < |delta 1 (coord f j x) v|}
theorem steep_cover [NeZero n] (un : Local.Unary) {F : (I → ℝ) → Set (Space 2)} (hF : Format true F)
    {f : Map I n} (hf : Enc f) (j : Fin n) (hr : 0 < r) :
    Has (Valid F f) r (fun x => f x '' steep F f j (2*r+1) x) := by
  let N := 2*r+1
  obtain ⟨K,g,hg,H⟩ := inverse_sheets un (hf j) N
  apply has_gather (S := fun i x => (pull f (g i) x) '' domain F f j (g i) N x)
    (fun i => branch_cover un hF hf j (hg i) hr)
  intro x hx z hz
  obtain ⟨w,hw,rfl⟩ := hz
  let v := chartSwap (coord f j x) w
  have e : Generic14.xy (v 0) (w 1) = w := by funext i;fin_cases i <;> rfl
  have s : coord f j x w = v 1 := rfl
  have hi : invRel (coord f j) N (Sum.elim x v) 0 (w 1) := by
    change Generic14.xy (v 0) (w 1) ∈ allowed (coord f j) x ∧ Generic14.xy (v 0) (w 1) ∈ smoothLocus N (coord f j) x ∧
      ¬ |delta 1 (coord f j x) (Generic14.xy (v 0) (w 1))| ≤ 1 ∧ coord f j x (Generic14.xy (v 0) (w 1)) = v 1
    rw [e]
    refine ⟨?_,mem_iInter.mp hw.2.1 j,not_le.mpr hw.2.2.2,s⟩
    intro k;fin_cases k
    · exact hx.2 _ hw.1 j
    · exact hx.1 _ hw.1 0
    exact hx.1 _ hw.1 1
  obtain ⟨i,ei⟩ := H x v (w 1) hi
  have en : chartSwap (g i x) v = w := by
    funext k;fin_cases k
    · rfl
    exact ei
  refine ⟨i,v,⟨?_,?_⟩,?_⟩
  · change invRel (coord f j) N (Sum.elim x v) 0 (g i x v)
    rwa [ei]
  · change chartSwap (g i x) v ∈ F x ∩ (regular f N x ∩ dominant f j x)
    rw [en];exact ⟨hw.1,hw.2.1,hw.2.2.1⟩
  change f x (chartSwap (g i x) v) = f x w
  rw [en]

/-- Arbitrary finite-dimensional definable image of an arbitrary bounded plane set:
no assumed differentiability of any input function, no bound on its slopes, no
analyticity, no prescribed graph decomposition. All constants precede all real
family parameter values; the same charts control every output coordinate. -/
theorem planar_image [NeZero n] (un : Local.Unary) {F : (I → ℝ) → Set (Space 2)} (hF : Format true F)
    {f : Map I n} (hf : Enc f) (hr : 0 < r) :
    Has (Valid F f) r (fun x => f x '' F x) := by
  classical
  let N := 2*r+1
  let many (x : I → ℝ) := ⋃ j, f x '' steep F f j N x
  have H : Has (Valid F f) r many := by
    apply has_gather (S := fun j x => f x '' steep F f j N x) (fun j => steep_cover un hF hf j hr)
    exact fun _ _ _ h => mem_iUnion.mp h
  apply has_pair (bad_cover un hF hf N hr) (R := fun x => f x '' F x)
    (T := fun x => f x '' (F x ∩ regular f N x))
  · apply has_pair (low_cover un hF hf hr) H
    intro x _ z hz
    obtain ⟨v,⟨hv,hs⟩,rfl⟩ := hz
    by_cases low : v ∈ small f x
    · exact .inl ⟨v,⟨hv,hs,low⟩,rfl⟩
    apply Or.inr
    let L (j : Fin n) := |delta 1 (coord f j x) v|
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ L Finset.univ_nonempty
    have m (k : Fin n) : L k ≤ L j := hj k (Finset.mem_univ _)
    have l : 1 < L j := by
      by_contra! hh
      exact low (fun k => (m k).trans hh)
    exact mem_iUnion.mpr ⟨j,v,⟨hv,hs,m,l⟩,rfl⟩
  intro x _ z hz
  obtain ⟨v,hv,rfl⟩ := hz
  by_cases hs : v ∈ regular f N x
  · exact .inr ⟨v,⟨hv,hs⟩,rfl⟩
  exact .inl ⟨v,⟨hv,hs⟩,rfl⟩

theorem planar_image_strong [NeZero n] (un : Local.Unary) {F : (I → ℝ) → Set (Space 2)} (hF : Format true F)
    {f : Map I n} (hf : Enc f) (r : ℕ) :
    ∃ K B : ℕ, ∀ x, (∀ v ∈ F x, inBox v) → (∀ v ∈ F x, inBox (f x v)) →
      StrongCover 2 r K B (f x '' F x) := by
  obtain ⟨K,B,H⟩ := planar_image un hF hf (r := r+1) (by omega)
  exact ⟨K,B,fun x h1 h2 => strong_cover_higher (H x ⟨h1,h2⟩) (by omega)⟩
end EAC.ResultI.Count.HP.Uniform.VectorPivot14
end
