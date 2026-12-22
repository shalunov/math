module
public import IntrinsicImages14
public import PlanarImage14
public import PrincipalSurface14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Generic14
open Geo SurfaceCount SurfaceSigns Product14
variable {I : Type} {n p r : ℕ} {b : Bool}

def activeImage (F : (I → ℝ) → Set (Space n)) (g : (I → ℝ) → Space p → Space n) (x : I → ℝ) :=
  {v | inBox v ∧ inBox (g x v) ∧ g x v ∈ F x}

theorem active_form {F : (I → ℝ) → Set (Space n)} (hF : Format b F)
    {g : (I → ℝ) → Space p → Space n} (hg : ∀ j, SliceGraph b (fun x v => g x v j)) :
    Format b (activeImage F g) := by
  apply format_of
  intro α U x v hx hv
  have hbox : Form b U (fun a => inBox (v a)) := by
    apply Form.all
    intro j
    exact (((lt (hv j) (c (-1))).neg).conj (lt (c 1) (hv j)).neg).congr fun _ => by rw [abs_le];simp
  refine hbox.conj ((vector_box_test hg hx hv).conj ?_)
  apply plugMap hg hx hv (fun a w => w ∈ F (x a))
  exact evalFormat hF (fun j => old (hx j) n) (freshV b U n)

/-- The boxed fibre equals the finite union, without extra image points. The same
maps and parametrized domains are used over every member of the input format. -/
theorem intrinsic_exact [Fintype I] (u : Scalar b) (un : b = true → Local.Unary)
    {F : (I → ℝ) → Set (Space n)} (hF : Format b F) (hp : 0 < p) :
    ∃ K : ℕ, ∃ g : Fin K → (I → ℝ) → Space p → Space n,
      (∀ k j, SliceGraph b (fun x v => g k x v j)) ∧
      (∀ k, Format b (activeImage F (g k))) ∧
      ∀ x, DimLE p (F x) → {v ∈ F x | inBox v} = ⋃ k, g k x '' activeImage F (g k) x := by
  obtain ⟨K,g,hg,H⟩ := intrinsic_images u un n p hp F hF
  refine ⟨K,g,hg,fun i => active_form hF (hg i),?_⟩
  intro x hd
  ext z
  constructor
  · rintro ⟨hz,hb⟩
    obtain ⟨k,v,hv,he⟩ := H x hd z hz hb
    apply mem_iUnion.mpr
    exact ⟨k,v,⟨hv,he.symm ▸ hb,he.symm ▸ hz⟩,he⟩
  intro h
  obtain ⟨k,v,hv,rfl⟩ := mem_iUnion.mp h
  exact ⟨hv.2.2,hv.2.1⟩

/-- Conditional only on unary tameness, every definable set of intrinsic
dimension at most two has uniformly bounded genuine mixed jets in *any* ambient
dimension. Nothing is inferred about cases of intrinsic dimension above two. -/
theorem all_surfaces_strong (un : Local.Unary) (n r : ℕ) : StrongUnitCharts n 2 r := by
  cases n with
  | zero =>
    intro A hA hd hb
    refine ⟨1,0,fun X _ => ⟨fun _ _ => 0,fun _ j => j.elim0,fun z _ => ⟨0,fun _ => 1/2,?_,Subsingleton.elim _ _⟩⟩⟩
    exact fun _ => by norm_num
  | succ n =>
    classical
    intro A hA hd hb
    obtain ⟨I,inst,F,hF,hA⟩ := hA
    obtain ⟨D,g,hg,hD,cg⟩ := intrinsic_exact (of_unary un) (fun _ => un) hF (p := 2) (by omega)
    choose k b ht using fun j => VectorPivot14.planar_image_strong un (hD j) (hg j) (r+1)
    obtain ⟨B,hB⟩ := Finite.bddAbove_range b
    refine ⟨Fintype.card (Σ j, Fin (k j)),B,?_⟩
    intro X hX
    obtain ⟨x,rfl⟩ := hA X hX
    let S j := g j x '' activeImage F (g j) x
    apply strong_cover_higher (s := r+1) _ (Nat.lt_succ_self r)
    apply gather (k := k) S (fun j => increase (weaken_cover
      (ht j x (fun _ hv => hv.1) (fun _ hv => hv.2.1))) (hB (mem_range_self j)))
    intro z hz
    have hi : z ∈ {v ∈ F x | inBox v} := ⟨hz,hb _ hX z hz⟩
    rw [cg x (hd _ hX)] at hi
    exact mem_iUnion.mp hi

theorem all_surfaces (un : Local.Unary) (n r : ℕ) : UnitCharts n 2 r := (all_surfaces_strong un n r).weak
end EAC.ResultI.Count.HP.Uniform.Generic14
end
