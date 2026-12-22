module
public import TameSmoothLocus14
public import HorizontalCatalogue14
public import TameStrong14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Generic14
open Geo SurfaceCount SurfaceSigns Product14
variable {b : Bool} {I : Type} {p n r : ℕ}

theorem curve_cover [Fintype I] {f : (I → ℝ) → ℝ → Space n} {P : (I → ℝ) → ℝ → Prop}
    (u : Scalar b) (hf : Curve b f) (hP : Test b P) (hr : 0 < r) :
    ∃ K B : ℕ, ∀ x, (∀ t, P x t → inBox (f x t)) → cover 2 r K B (Span (f x) (P x)) := by
  obtain ⟨K,H⟩ := Exact14.uniform_curves u hf hP r
  obtain ⟨B,hB⟩ := profile_jet hr (speed n)
  refine ⟨K,B,fun x hb => ?_⟩
  obtain ⟨D,hd⟩ := H x hb
  let f' (i : Fin K) (v : Space 1) (j : Fin n) := (D i).val j 0 ((v 0)^r)
  refine ⟨fun i v => f' i (fun _ => v 0),fun i j => pull0_jet (hB _ ((D i).2 j)),?_⟩
  intro z hz
  obtain ⟨i,t,ht,et,_⟩ := hd z hz
  obtain ⟨v,hv,ev⟩ := power_onto hr ht
  refine ⟨i,fun _ => v,fun _ => hv,?_⟩
  funext j
  change (D i).val j 0 (v^r) = z j
  rw [ev,et j]

theorem vector_box_test {f : (I → ℝ) → Space p → Space n} (hf : ∀ j, SliceGraph b (fun x v => f x v j))
    {α : Type} {U : Set (α → ℂ)} {x : α → I → ℝ} {z : α → Space p} (hx : V b U x) (hz : V b U z) :
    Form b U (fun a => inBox (f (x a) (z a))) := by
  apply Form.all
  intro j
  apply plugValue (f := fun x v => f x v j) (hf j) hx hz (fun _ v => |v| ≤ 1)
  exact (((lt (fresh b _) (c (-1))).neg).conj ((lt (c 1) (fresh b _)).neg)).congr fun _ => by rw [abs_le];simp

theorem image_one [Fintype I] {F : (I → ℝ) → Set (Space p)} (hF : Format b F)
    {f : (I → ℝ) → Space p → Space n} (hf : ∀ j, SliceGraph b (fun x v => f x v j))
    (u : Scalar b) (hr : 0 < r) :
    ∃ K B, ∀ x, DimLE 1 (F x) → (∀ z ∈ F x, inBox (f x z)) →
      cover 2 r K B (f x '' F x) := by
  classical
  obtain ⟨N,g,hg,covers⟩ := Ruled.param_curves u hF
  let G (i : Fin N) (x : I → ℝ) (t : ℝ) := f x (g i x t)
  let P (i : Fin N) (x : I → ℝ) (t : ℝ) := g i x t ∈ F x
  have hG (i : Fin N) : Curve b (G i) := by
    intro j α U x t y hx ht hy
    apply Ruled.plug_curve (hg i) hx ht (fun a z => f (x a) z j = y a)
    exact hf j (fun k => old (hx k) p) (freshV b U p) (old hy p)
  have hP (i : Fin N) : Test b (P i) := by
    intro α U x t hx ht
    apply Ruled.plug_curve (hg i) hx ht (fun a z => z ∈ F (x a))
    exact evalFormat hF (x := fun a => x a.1) (fun k => old (hx k) p) (freshV b U p)
  choose num bound H using fun i => curve_cover u (hG i) (hP i) hr
  obtain ⟨B,hB⟩ := Finite.bddAbove_range bound
  refine ⟨Fintype.card (Σ i, Fin (num i)),B,fun x hd hb => ?_⟩
  apply SurfaceCount.gather (k := num) (fun i => Span (G i x) (P i x)) (fun i =>
    increase (H i x (fun t ht => hb _ ht)) (hB (mem_range_self i)))
  rintro z ⟨v,hv,rfl⟩
  obtain ⟨i,t,ht,et⟩ := covers x hd v hv
  exact ⟨i,t,ht,by change g i x t ∈ F x; rwa [et],congrArg (f x) et⟩
end EAC.ResultI.Count.HP.Uniform.Generic14
end
