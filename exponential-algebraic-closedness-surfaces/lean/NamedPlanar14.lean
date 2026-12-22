module
public import NamedReady14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.VectorPivot14
open Geo SurfaceCount SurfaceSigns Product14 Generic14 Trace14 Capture14
variable {I : Type} [Fintype I] {n r : ℕ}
theorem low_named [NeZero n] (un : Local.Unary) {F : (I → ℝ) → Set (Space 2)} (hF : Format true F)
    {f : Map I n} (hf : Enc f) (hr : 0 < r) :
    Named true (Valid F f) r (fun x => f x '' (F x ∩ (regular f (2*r+1) x ∩ small f x))) := by
  let N := 2*r+1
  let S (x : I → ℝ) := F x ∩ (regular f N x ∩ small f x)
  have hS : Format true S := hF.conj ((regular_form hf N).conj (small_form hf))
  obtain ⟨W,hW,K,B,H⟩ := named_smooth (of_unary un) hS (f := f) hf hr 1
  refine ⟨W,hW,K,B,fun x hx => H x (fun v hv => hx.1 v hv.1) (fun v hv => hx.2 v hv.1) ?_⟩
  intro j v hv
  have smooth := regular_smooth hv.2.1 j
  refine ⟨coord f j x,smooth,EventuallyEq.rfl,?_⟩
  have hp : (N : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by dsimp [N];omega)
  rw [← delta_eq_part (smooth.differentiableAt hp)]
  simpa using hv.2.2 j
theorem bad_named (un : Local.Unary) {F : (I → ℝ) → Set (Space 2)} (hF : Format true F)
    {f : Map I n} (hf : Enc f) (N : ℕ) (hr : 0 < r) :
    Named true (Valid F f) r (fun x => f x '' (F x ∩ (regular f N x)ᶜ)) := by
  let S (x : I → ℝ) := F x ∩ (regular f N x)ᶜ
  have hS : Format true S := hF.conj (regular_form hf N).neg
  obtain ⟨W,hW,K,B,H⟩ := named_one hS (f := f) hf (of_unary un) hr
  refine ⟨W,hW,K,B,fun x hx => H x ⟨shrink_dim inter_subset_right (lower_of_empty ?_),fun v hv => hx.2 v hv.1⟩⟩
  exact interior_eq_empty_iff_dense_compl.mpr (by simpa using regular_dense un hf N x)
theorem branch_named [NeZero n] (un : Local.Unary) {F : (I → ℝ) → Set (Space 2)} (hF : Format true F)
    {f : Map I n} (hf : Enc f) (j : Fin n) {g : (I → ℝ) → Space 2 → ℝ} (hg : SliceGraph true g)
    (hr : 0 < r) :
    Named true (Valid F f) r (fun x => (pull f g x) '' domain F f j g (2*r+1) x) := by
  let N := 2*r+1
  let D := domain F f j g N
  have hD : Format true D := domain_form hF hf j hg N
  let A (x : I → ℝ) := D x ∩ {v | ContinuousAt (g x) v}
  let E (x : I → ℝ) := D x ∩ {v | ¬ ContinuousAt (g x) v}
  have hA : Format true A := hD.conj (continuous_form hg)
  have hE : Format true E := hD.conj (continuous_form hg).neg
  have henc := pull_enc hf hg
  obtain ⟨W,hW,K,B,H⟩ := named_smooth (of_unary un) hA (f := pull f g) henc hr 1
  obtain ⟨Y,hY,L,C,Q⟩ := named_one hE (f := pull f g) henc (of_unary un) hr
  have ok (x) (hx : Valid F f x) (v) (hv : v ∈ D x) : inBox (pull f g x v) := hx.2 _ hv.2.1
  apply named_pair (S := fun x => (pull f g x) '' A x) (T := fun x => (pull f g x) '' E x)
  · refine ⟨W,hW,K,B,fun x hx => H x (fun v hv => box_source hv.1) (fun v hv => ok x hx v hv.1) ?_⟩
    intro k v hv
    simpa only [Nat.cast_one] using good_germs (show 0 < N by dsimp [N];omega) inter_subset_left hv hv.2.continuousWithinAt k
  · exact ⟨Y,hY,L,C,fun x hx => Q x ⟨shrink_dim inter_subset_right (lower_of_empty (cont_fail_empty un hg x)),
       fun v hv => ok x hx v hv.1⟩⟩
  · exact fun _ _ => image_mono inter_subset_left
  · exact fun _ _ => image_mono inter_subset_left
  intro x _ z hz
  obtain ⟨v,hv,rfl⟩ := hz
  by_cases h : ContinuousAt (g x) v
  · exact Or.inl ⟨v,⟨hv,h⟩,rfl⟩
  exact Or.inr ⟨v,⟨hv,h⟩,rfl⟩
theorem steep_named [NeZero n] (un : Local.Unary) {F : (I → ℝ) → Set (Space 2)} (hF : Format true F)
    {f : Map I n} (hf : Enc f) (j : Fin n) (hr : 0 < r) :
    Named true (Valid F f) r (fun x => f x '' steep F f j (2*r+1) x) := by
  let N := 2*r+1
  obtain ⟨K,g,hg,H⟩ := inverse_sheets un (hf j) N
  apply named_gather (S := fun i x => (pull f (g i) x) '' domain F f j (g i) N x)
    (fun i => branch_named un hF hf j (hg i) hr)
  · rintro x _ i z ⟨v,hv,rfl⟩
    exact ⟨chartSwap (g i x) v,⟨hv.2.1,hv.2.2.1,hv.2.2.2,lt_of_not_ge hv.1.2.2.1⟩,rfl⟩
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
theorem planar_named [NeZero n] (un : Local.Unary) {F : (I → ℝ) → Set (Space 2)} (hF : Format true F)
    {f : Map I n} (hf : Enc f) (hr : 0 < r) :
    Named true (Valid F f) r (fun x => f x '' F x) := by
  classical
  let N := 2*r+1
  let many (x : I → ℝ) := ⋃ j, f x '' steep F f j N x
  have H : Named true (Valid F f) r many := by
    apply named_gather (S := fun j x => f x '' steep F f j N x) (fun j => steep_named un hF hf j hr)
    · exact fun x _ j => subset_iUnion (fun j => f x '' steep F f j N x) j
    exact fun _ _ _ h => mem_iUnion.mp h
  apply named_pair (bad_named un hF hf N hr) (R := fun x => f x '' F x)
    (T := fun x => f x '' (F x ∩ regular f N x))
  · apply named_pair (low_named un hF hf hr) H
    · exact fun _ _ => image_mono (fun v hv => ⟨hv.1,hv.2.1⟩)
    · intro x _ z hz
      obtain ⟨j,v,hv,rfl⟩ := mem_iUnion.mp hz
      exact ⟨v,⟨hv.1,hv.2.1⟩,rfl⟩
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
  · exact fun _ _ => image_mono inter_subset_left
  · exact fun _ _ => image_mono inter_subset_left
  intro x _ z hz
  obtain ⟨v,hv,rfl⟩ := hz
  by_cases hs : v ∈ regular f N x
  · exact .inr ⟨v,⟨hv,hs⟩,rfl⟩
  exact .inl ⟨v,⟨hv,hs⟩,rfl⟩

end EAC.ResultI.Count.HP.Uniform.VectorPivot14
end
