module
public import PivotPieces14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.VectorPivot14
open Geo SurfaceCount SurfaceSigns Product14 Generic14 Trace14 Capture14
variable {I : Type} [Fintype I] {n r : ℕ}
def Valid (F : (I → ℝ) → Set (Space 2)) (f : Map I n) (x : I → ℝ) :=
  (∀ v ∈ F x, inBox v) ∧ ∀ v ∈ F x, inBox (f x v)
def Has {A : Type} (Good : A → Prop) (r : ℕ) (S : A → Set (Space n)) :=
  ∃ K B, ∀ x, Good x → cover 2 r K B (S x)
theorem has_gather {J A : Type} [Fintype J] {S : J → A → Set (Space n)} {T : A → Set (Space n)}
    {good : A → Prop} (h : ∀ j, Has good r (S j))
    (hs : ∀ x, good x → ∀ z ∈ T x, ∃ j, z ∈ S j x) : Has good r T := by
  classical
  choose k b H using h
  obtain ⟨B,hB⟩ := Finite.bddAbove_range b
  exact ⟨Fintype.card (Σ j, Fin (k j)),B,fun x hx =>
    gather (k := k) (fun j => S j x) (fun j => increase (H j x hx) (hB (mem_range_self j))) (hs x hx)⟩
theorem has_pair {A : Type} {S T R : A → Set (Space n)} {good : A → Prop}
    (ha : Has good r S) (hb : Has good r T)
    (h : ∀ x, good x → ∀ z ∈ R x, z ∈ S x ∨ z ∈ T x) : Has good r R := by
  apply has_gather (S := fun (j : Bool) => cond j S T)
  · intro j;cases j
    · exact hb
    exact ha
  intro x hx z hz
  rcases h x hx z hz with a|b
  · exact ⟨true,a⟩
  exact ⟨false,b⟩
theorem shrink_dim {p q : ℕ} {S T : Set (Space p)} (h : S ⊆ T) (d : DimLE q T) : DimLE q S :=
  fun s => eq_empty_of_subset_empty ((interior_mono (image_mono h)).trans (d s).le)
theorem weakC {p r K B : ℕ} {X : Set (Space n)} (h : StrongCover p r K B X) : cover p r K B X := by
  obtain ⟨g,hg,hc⟩ := h
  exact ⟨g,fun i j => (hg i j).weak,hc⟩
theorem low_cover [NeZero n] (un : Local.Unary) {F : (I → ℝ) → Set (Space 2)} (hF : Format true F)
    {f : Map I n} (hf : Enc f) (hr : 0 < r) :
    Has (Valid F f) r (fun x => f x '' (F x ∩ (regular f (2*r+1) x ∩ small f x))) := by
  let N := 2*r+1
  let S (x : I → ℝ) := F x ∩ (regular f N x ∩ small f x)
  have hS : Format true S := hF.conj ((regular_form hf N).conj (small_form hf))
  obtain ⟨K,B,H⟩ := principal_log_vector un hS (f := f) hf hr 1
  refine ⟨K,B,fun x hx => weakC (H x (fun v hv => hx.1 v hv.1) (fun v hv => hx.2 v hv.1) ?_)⟩
  intro j v hv
  have smooth := regular_smooth hv.2.1 j
  refine ⟨coord f j x,smooth,EventuallyEq.rfl,?_⟩
  have hp : (N : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by dsimp [N];omega)
  rw [← delta_eq_part (smooth.differentiableAt hp)]
  simpa using hv.2.2 j
theorem bad_cover (un : Local.Unary) {F : (I → ℝ) → Set (Space 2)} (hF : Format true F)
    {f : Map I n} (hf : Enc f) (N : ℕ) (hr : 0 < r) :
    Has (Valid F f) r (fun x => f x '' (F x ∩ (regular f N x)ᶜ)) := by
  let S (x : I → ℝ) := F x ∩ (regular f N x)ᶜ
  have hS : Format true S := hF.conj (regular_form hf N).neg
  obtain ⟨K,B,H⟩ := image_one hS (f := f) hf (of_unary un) hr
  refine ⟨K,B,fun x hx => H x (shrink_dim inter_subset_right (lower_of_empty ?_)) (fun v hv => hx.2 v hv.1)⟩
  exact interior_eq_empty_iff_dense_compl.mpr (by simpa using regular_dense un hf N x)
theorem branch_cover [NeZero n] (un : Local.Unary) {F : (I → ℝ) → Set (Space 2)} (hF : Format true F)
    {f : Map I n} (hf : Enc f) (j : Fin n) {g : (I → ℝ) → Space 2 → ℝ} (hg : SliceGraph true g)
    (hr : 0 < r) :
    Has (Valid F f) r (fun x => (pull f g x) '' domain F f j g (2*r+1) x) := by
  let N := 2*r+1
  let D := domain F f j g N
  have hD : Format true D := domain_form hF hf j hg N
  let A (x : I → ℝ) := D x ∩ {v | ContinuousAt (g x) v}
  let E (x : I → ℝ) := D x ∩ {v | ¬ ContinuousAt (g x) v}
  have hA : Format true A := hD.conj (continuous_form hg)
  have hE : Format true E := hD.conj (continuous_form hg).neg
  have henc := pull_enc hf hg
  obtain ⟨K,B,H⟩ := principal_log_vector un hA (f := pull f g) henc hr 1
  obtain ⟨L,C,Q⟩ := image_one hE (f := pull f g) henc (of_unary un) hr
  have ok (x) (hx : Valid F f x) (v) (hv : v ∈ D x) : inBox (pull f g x v) := hx.2 _ hv.2.1
  apply has_pair (S := fun x => (pull f g x) '' A x) (T := fun x => (pull f g x) '' E x)
  · refine ⟨K,B,fun x hx => weakC (H x (fun v hv => box_source hv.1) (fun v hv => ok x hx v hv.1) ?_)⟩
    intro k v hv
    simpa only [Nat.cast_one] using good_germs (show 0 < N by dsimp [N];omega) inter_subset_left hv hv.2.continuousWithinAt k
  · exact ⟨L,C,fun x hx => Q x (shrink_dim inter_subset_right (lower_of_empty (cont_fail_empty un hg x)))
       (fun v hv => ok x hx v hv.1)⟩
  intro x _ z hz
  obtain ⟨v,hv,rfl⟩ := hz
  by_cases h : ContinuousAt (g x) v
  · exact Or.inl ⟨v,⟨hv,h⟩,rfl⟩
  exact Or.inr ⟨v,⟨hv,h⟩,rfl⟩
end EAC.ResultI.Count.HP.Uniform.VectorPivot14
end
