module
public import IntrinsicBanks14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Minor14
open Geo Generic14 SurfaceCount SurfaceSigns Tame14 Product14
variable {p n r N : ℕ} {b : Bool}

theorem named_one_step [Nonempty (Fin (p+1))] (un : Tameness b) (hN : 0 < N)
    (old : NamedImages b p n r) (norm : NamedOpen b (p+1) n N r)
    {I : Type} [Fintype I] {F : (I → ℝ) → Set (Space (p+1))} (hF : Format b F)
    {f : (I → ℝ) → Space (p+1) → Space n} (hf : enc b f) :
    ExactBank b (p+1) r (fun x => boxed (F x) (f x)) (fun x => f x '' F x) := by
  classical
  obtain ⟨U,hU,hu⟩ := generic_smooth_maps un N hf
  let D (x : I → ℝ) := F x ∩ U x
  have hD : Format b D := hF.conj hU
  have reg (x) (z) (hz : z∈ D x) : ContDiffAt ℝ N (f x) z := (hu x).2.2.2 z hz.2
  let E (x : I → ℝ) := F x \ U x
  have hE : Format b E := hF.conj hU.neg
  let good (x : I → ℝ) := boxed (F x) (f x)
  have baseE : ExactBank b (p+1) r good (fun x => f x '' E x) := by
    exact (old hE hf).pad.guard fun x hx => ⟨VectorPivot14.shrink_dim (fun _ hv => hv.2) (hu x).2.2.1,fun _ hv => hx.1 _ hv.1,fun _ hv => hx.2 _ hv.1⟩
  choose k G hG get using fun s : Index (p+1) n => inverse_ranks un.scalar hD hf s hN
  let J := Σ s : Index (p+1) n, Fin (k s)
  let W (a : J) := G a.1 a.2
  let S (a : J) := sheet D f a.1 (W a)
  let H (a : J) (x : I → ℝ) := f x ∘ W a x
  have hH (a : J) : enc b (H a) := fun j => comp_graph (g := fun x v => f x v j) (hG a.1 a.2) (hf j)
  have hS (a : J) : Format b (S a) := sheet_format hD hf a.1 (hG a.1 a.2)
  choose A hA prop deriv using fun a : J => sheet_split un hD hf a.1 (hG a.1 a.2) hN
  have box (a : J) (x) (hx : good x) : boxed (S a x) (H a x) :=
    ⟨fun _ hv => sheet_box hv (fun _ hz => hx.1 _ hz.1) (fun _ hz => hx.2 _ hz.1),
      fun _ hv => hx.2 _ hv.1.1⟩
  have full (a : J) : ExactBank b (p+1) r good (fun x => H a x '' S a x) := by
    let V (j : Bool) (x : I → ℝ) := if j then A a x else S a x \ A a x
    apply exact_join (S := fun j x => H a x '' V j x)
    · intro j
      cases j with
      | false =>
        have hV : Format b (V false) := (hS a).conj (hA a).neg
        exact (old hV (hH a)).pad.guard fun x hx => ⟨(prop a x).2.2,
          fun _ hv => (box a x hx).1 _ hv.1,fun _ hv => (box a x hx).2 _ hv.1⟩
      | true =>
        exact (norm (hA a) (hH a)).guard fun x hx => ⟨⟨fun _ hv => (box a x hx).1 _ ((prop a x).2.1 hv),
          fun _ hv => (box a x hx).2 _ ((prop a x).2.1 hv)⟩,(prop a x).1,deriv a x (reg x)⟩
    · intro x hx j
      cases j
      · exact image_mono sdiff_subset
      exact image_mono (prop a x).2.1
    rintro x _ z ⟨v,hv,rfl⟩
    by_cases h : v∈A a x
    · exact ⟨true,v,h,rfl⟩
    exact ⟨false,v,⟨hv,h⟩,rfl⟩
  let V (j : Option J) x := j.elim (f x '' E x) (fun a => H a x '' S a x)
  apply exact_join (S := V)
  · rintro (_|a)
    · exact baseE
    exact full a
  · intro x hx j
    cases j with
    | none => exact image_mono sdiff_subset
    | some a =>
      rintro z ⟨v,hv,rfl⟩
      exact ⟨W a x v,hv.1.1,rfl⟩
  rintro x _ z ⟨w,hw,rfl⟩
  by_cases h : w∈U x
  · obtain ⟨s,hs⟩ := max_exists (f x) w
    let v := minorMap (f x) s w
    have hW : w ∈ fibre D f s x v := ⟨⟨hw,h⟩,hs,rfl⟩
    obtain ⟨i,ei⟩ := get s x (reg x) v w hW
    refine ⟨some ⟨s,i⟩,v,?_,congrArg (f x) ei⟩
    change G s i x v ∈ fibre D f s x v
    rwa [ei]
  exact ⟨none,w,⟨hw,h⟩,rfl⟩

theorem named_images_step (un : Tameness b) (hN : 0 < N) (old : NamedImages b p n r)
    (norm : NamedOpen b (p+1) n N r) : NamedImages b (p+1) n r := by
  classical
  intro I inst m F f hF hf
  obtain ⟨D,g,hg,hD,cg⟩ := intrinsic_exact un.scalar un hF (p := p+1) (by omega)
  let H (i : Fin D) (x : I → ℝ) := f x ∘ g i x
  have hH (i : Fin D) : enc b (H i) := fun j => comp_graph (g := fun x v => f x v j) (hg i) (hf j)
  let P (x : I → ℝ) := DimLE (p+1) (F x) ∧ boxed (F x) (f x)
  apply exact_join (S := fun i x => H i x '' activeImage F (g i) x)
  · intro i
    exact (named_one_step un hN old norm (hD i) (hH i)).guard fun x hx => ⟨fun _ hv => hv.1,fun _ hv => hx.2.2 _ hv.2.2⟩
  · rintro x _ i y ⟨w,hw,rfl⟩
    exact ⟨g i x w,hw.2.2,rfl⟩
  rintro x hx z ⟨v,hv,rfl⟩
  have hi : v ∈ {w ∈ F x | inBox w} := ⟨hv,hx.2.1 _ hv⟩
  rw [cg x hx.1] at hi
  obtain ⟨i,w,hw,he⟩ := mem_iUnion.mp hi
  exact ⟨i,w,hw,congrArg (f x) he⟩

theorem named_images_two [NeZero n] (un : Tameness b) (hr : 0<r) : NamedImages b 2 n r := by
  classical
  intro I inst m F f hF hf
  obtain ⟨D,g,hg,hD,cg⟩ := intrinsic_exact un.scalar un hF (p := 2) (by omega)
  let H (i : Fin D) (x : I → ℝ) := f x ∘ g i x
  have hH (i : Fin D) : enc b (H i) := fun j => comp_graph (g := fun x v => f x v j) (hg i) (hf j)
  apply exact_join (S := fun i x => H i x '' activeImage F (g i) x)
  · intro i
    have named : ExactBank b 2 r (VectorPivot14.Valid (activeImage F (g i)) (H i)) (fun x => H i x '' activeImage F (g i) x) :=
      Tame14.planar_named un (hD i) (hH i) hr
    exact named.guard fun x hx => ⟨fun _ hv => hv.1,fun _ hv => hx.2.2 _ hv.2.2⟩
  · rintro x hx i y ⟨w,hw,rfl⟩
    exact ⟨g i x w,hw.2.2,rfl⟩
  rintro x hx y ⟨v,hv,rfl⟩
  have hi : v ∈ {w ∈ F x | inBox w} := ⟨hv,hx.2.1 _ hv⟩
  rw [cg x hx.1] at hi
  obtain ⟨i,w,hw,he⟩ := mem_iUnion.mp hi
  exact ⟨i,w,hw,congrArg (f x) he⟩

theorem named_open_of_images (H : NamedImages b p n r) : NamedOpen b p n N r := by
  intro I inst F f hF hf
  exact (H hF hf).guard fun x hx => ⟨ambient _,hx.1⟩
theorem named_three_iff [NeZero n] (un : Tameness b) (hN : 0<N) (hr : 0<r) :
    NamedImages b 3 n r ↔ NamedOpen b 3 n N r :=
  ⟨named_open_of_images,named_images_step un hN (named_images_two un hr)⟩
end EAC.ResultI.Count.HP.Uniform.Minor14
end
