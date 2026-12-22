module
public import UniformPlanarImage14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Tame14
open Geo SurfaceCount Generic14 SurfaceSigns Product14
variable {I : Type} {n p r : ℕ} {b : Bool}

theorem comp_graph {f : (I → ℝ) → Space p → Space n} (hf : ∀ j, SliceGraph b (fun x v => f x v j))
    {g : (I → ℝ) → Space n → ℝ} (hg : SliceGraph b g) :
    SliceGraph b (fun x v => g x (f x v)) := by
  intro α U x v y hx hv hy
  apply plugMap hf hx hv (fun a w => g (x a) w = y a)
  exact hg (fun i => old (hx i) n) (freshV b U n) (old hy n)

theorem image_two [Fintype I] (un : Tameness b) {F : (I → ℝ) → Set (Space p)} (hF : Format b F)
    {f : (I → ℝ) → Space p → Space n} (hf : ∀ j, SliceGraph b (fun x v => f x v j)) (r : ℕ) :
    ∃ K B : ℕ, ∀ x, DimLE 2 (F x) → (∀v∈ F x, inBox v) → (∀v∈F x, inBox (f x v)) →
      StrongCover 2 r K B (f x '' F x) := by
  cases n with
  | zero =>
    refine ⟨1,0,fun x hd hb hc => ⟨fun _ _ => 0,fun _ j => j.elim0,fun z _ => ⟨0,fun _ => 1/2,?_,Subsingleton.elim _ _⟩⟩⟩
    exact fun _ => by norm_num
  | succ n =>
    classical
    obtain ⟨D,g,hg,hD,cg⟩ := intrinsic_exact un.scalar un hF (p := 2) (by omega)
    let m (i : Fin D) (x : I → ℝ) (w : Space 2) := f x (g i x w)
    have hm (i : Fin D) : Encoded b (m i) := fun j => comp_graph (g := fun x v => f x v j) (hg i) (hf j)
    choose k a H using fun i => Tame14.planar_image_strong un (hD i) (hm i) (r+1)
    obtain ⟨B,hB⟩ := Finite.bddAbove_range a
    refine ⟨Fintype.card (Σ i, Fin (k i)),B,?_⟩
    intro x hd hb hc
    apply strong_cover_higher (s := r+1) _ (Nat.lt_succ_self r)
    apply gather (k := k) (fun i => m i x '' activeImage F (g i) x) (fun i => increase (weaken_cover
      (H i x (fun _ hu => hu.1) (fun _ hu => hc _ hu.2.2))) (hB (mem_range_self i)))
    rintro z ⟨v,hv,rfl⟩
    have hi : v ∈ {w ∈ F x | inBox w} := ⟨hv,hb _ hv⟩
    rw [cg x hd] at hi
    obtain ⟨i,w,hw,ew⟩ := mem_iUnion.mp hi
    exact ⟨i,w,hw,congrArg (f x) ew⟩

theorem surfaces [Fintype I] (un : Tameness b) {F : (I → ℝ) → Set (Space n)} (hF : Format b F) (r : ℕ) :
    ∃ K B, ∀ x, DimLE 2 (F x) → (∀z ∈ F x, inBox z) → StrongCover 2 r K B (F x) := by
  obtain ⟨K,B,H⟩ := image_two un hF (f := fun _ z => z) (fun j _ _ _ _ _ _ hv hy => eq (hv j) hy) r
  exact ⟨K,B,fun x hd hb => by simpa using H x hd hb hb⟩

/-- Unconditional, arbitrary ambient n. Constants are uniform in every actual
member of a fixed semialgebraic format, rather than per member. -/
theorem semialgebraic_surfaces_strong (n r : ℕ) (A : Set (Set (Space n))) (ha : Family false A)
    (hd : ∀ X ∈ A, DimLE 2 X) (hb : ∀ X ∈ A, ∀ x ∈ X, inBox x) :
    ∃ K B, ∀ X ∈ A, StrongCover 2 r K B X := by
  obtain ⟨I,inst,F,hF,hA⟩ := ha
  obtain ⟨K,B,H⟩ := surfaces (b := false) (by intro h;cases h) hF r
  refine ⟨K,B,?_⟩
  intro X hx
  obtain ⟨x,rfl⟩ := hA X hx
  exact H x (hd _ hx) (hb _ hx)
end EAC.ResultI.Count.HP.Uniform.Tame14
end
