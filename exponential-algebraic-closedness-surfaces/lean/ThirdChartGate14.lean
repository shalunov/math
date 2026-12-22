module
public import SmoothInduction14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Minor14
open Geo Generic14 SurfaceCount SurfaceSigns Tame14 Product14
variable {p n r N : ℕ} {b : Bool}

theorem images_step (un : Tameness b) (hN : 0 < N) (old : Images b p n r)
    (norm : OpenGate b (p+1) n N r) : Images b (p+1) n r := by
  classical
  intro I inst m F f hF hf
  obtain ⟨D,g,hg,hD,cg⟩ := intrinsic_exact un.scalar un hF (p := p+1) (by omega)
  let H (i : Fin D) (x : I → ℝ) := f x ∘ g i x
  have hH (i : Fin D) : enc b (H i) := fun j => comp_graph (g := fun x v => f x v j) (hg i) (hf j)
  let P (x : I → ℝ) := DimLE (p+1) (F x) ∧ boxed (F x) (f x)
  have all : COV (p+1) r P (fun x => f x '' F x) := by
    apply join (S := fun i x => H i x '' activeImage F (g i) x)
    · intro i
      obtain ⟨K,B,Q⟩ := one_step un hN old norm (hD i) (hH i)
      exact ⟨K,B,fun x hx => Q x ⟨fun _ hv => hv.1,fun _ hv => hx.2.2 _ hv.2.2⟩⟩
    rintro x hx z ⟨v,hv,rfl⟩
    have hi : v ∈ {w ∈ F x | inBox w} := ⟨hv,hx.2.1 _ hv⟩
    rw [cg x hx.1] at hi
    obtain ⟨i,w,hw,he⟩ := mem_iUnion.mp hi
    exact ⟨i,w,hw,congrArg (f x) he⟩
  obtain ⟨K,B,Q⟩ := all
  exact ⟨K,B,fun x hd hb => Q x ⟨hd,hb⟩⟩

theorem open_of_images (H : Images b p n r) : OpenGate b p n N r := by
  intro I inst F f hF hf
  obtain ⟨K,B,Q⟩ := H hF hf
  exact ⟨K,B,fun x hb _ _ => Q x (ambient _) hb⟩

theorem images_two (un : Tameness b) : Images b 2 n r := by
  intro I inst m F f hF hf
  obtain ⟨K,B,Q⟩ := image_two un hF hf r
  exact ⟨K,B,fun x hd hb => weaken_cover (Q x hd hb.1 hb.2)⟩

/-- All three-parameter singular sets, non-immersions, steep algebraic and
transcendental shapes, and exceptional values of any output rank have been
removed from this equivalence. Its right side is an actual analytic
parametrization problem (not taken as an unconditional principle). -/
theorem three_iff_open (un : Tameness b) (hN : 0 < N) :
    Images b 3 n r ↔ OpenGate b 3 n N r :=
  ⟨open_of_images,images_step un hN (images_two un)⟩

theorem iterate_images (un : Tameness b) {d : ℕ}
    (norm : ∀ k < d, ∃ N, 0<N ∧ OpenGate b (k+3) n N r) : Images b (d+2) n r := by
  induction d with
  | zero => exact images_two un
  | succ d ih =>
    obtain ⟨N,hN,H⟩ := norm d (by omega)
    exact images_step un hN (ih (fun k hk => norm k (by omega))) H

theorem all_shapes (un : Tameness b) {d : ℕ}
    (norm : ∀ k < d, ∃ N, 0<N ∧ OpenGate b (k+3) n N (r+1))
    (A : Set (Set (Space n))) (hA : Family b A) (hd : ∀X ∈ A, DimLE (d+2) X)
    (hb : ∀X∈ A, ∀z∈ X, inBox z) : ∃K B, ∀X∈A, StrongCover (d+2) r K B X := by
  obtain ⟨I,inst,F,hF,hA⟩ := hA
  obtain ⟨K,B,Q⟩ := iterate_images un norm hF (f := fun _ z => z) (fun j _ _ _ _ _ _ hz hy => eq (hz j) hy)
  refine ⟨K,B,?_⟩
  intro X hx
  obtain ⟨x,rfl⟩ := hA X hx
  have hh := Q x (hd _ hx) ⟨hb _ hx,hb _ hx⟩
  apply strong_cover_higher (s := r+1) _ (Nat.lt_succ_self r)
  simpa using hh
end EAC.ResultI.Count.HP.Uniform.Minor14
end
