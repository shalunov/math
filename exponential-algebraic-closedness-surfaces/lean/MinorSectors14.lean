module
public import MinorRanks14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Minor14
open Geo Generic14 SurfaceCount SurfaceSigns Tame14
variable {I : Type} {p n N : ℕ} {b : Bool}

def sheet (F : (I → ℝ) → Set (Space p)) (f : (I → ℝ) → Space p → Space n) (s : Index p n)
    (G : (I → ℝ) → Space p → Space p) (x : I → ℝ) :=
  {v | G x v ∈ fibre F f s x v}

theorem sheet_format {F : (I → ℝ) → Set (Space p)} (hF : Format b F)
    {f : (I → ℝ) → Space p → Space n} (hf : ∀j, SliceGraph b (fun x z => f x z j)) (s : Index p n)
    {G : (I → ℝ) → Space p → Space p} (hg : ∀j, SliceGraph b (fun x v => G x v j)) :
    Format b (sheet F f s G) := by
  apply format_of
  intro α U x v hx hv
  apply plugMap hg hx hv (fun a z => z ∈ fibre F f s (x a) (v a))
  exact fibre_test hF hf s (fun i => old (hx i) p) (fun i => old (hv i) p) (freshV b U p)

theorem sheet_box {F : (I → ℝ) → Set (Space p)} {f : (I → ℝ) → Space p → Space n} {s : Index p n}
    {G : (I → ℝ) → Space p → Space p} {x v} (hv : v ∈ sheet F f s G x)
    (hb : ∀z∈F x, inBox z) (hc : ∀z∈F x, inBox (f x z)) : inBox v := by
  intro j
  rw [← hv.2.2]
  change |extend (f x) (s j) (G x v)| ≤ 1
  rcases e : s j with a|a
  · exact hb _ hv.1 a
  exact hc _ hv.1 a

theorem small_remainder {D U : Set (Space (p+1))} (hu : Dense U) :
    DimLE p (D \ (interior D ∩ U)) := by
  apply lower_of_empty
  by_contra hn
  obtain ⟨z,hz,hU⟩ := hu.inter_open_nonempty (interior (D \ (interior D ∩ U))) isOpen_interior
    (nonempty_iff_ne_empty.mpr hn)
  have ex := interior_subset (s := D \ (interior D ∩ U)) hz
  exact ex.2 ⟨interior_mono sdiff_subset hz,hU⟩

theorem sheet_regular {F : (I → ℝ) → Set (Space p)} {f : (I → ℝ) → Space p → Space n}
    {s : Index p n} {G : (I → ℝ) → Space p → Space p} {x v} {A : Set (Space p)} (ha : v ∈ A)
    (ho : IsOpen A) (hs : A ⊆ sheet F f s G x) (hG : ContinuousAt (G x) v) (hN : 0 < N)
    (hF : ∀z∈F x, ContDiffAt ℝ N (f x) z) :
    ContDiffAt ℝ N (f x ∘ G x) v ∧ ∀ j i, |SurfaceSigns.part (fun w => f x (G x w) j) v i| ≤ 1 := by
  have hg := hs ha
  obtain ⟨g,_,ev,reg,sl⟩ := selected_inverse ha hG.continuousWithinAt (fun w hw => (hs hw).2.2) hN
    (hF _ hg.1) hg.2.1
  rw [ho.nhdsWithin_eq ha] at ev
  have he (j : Fin n) : (fun w => f x (G x w) j) =ᶠ[𝓝 v] extend (f x) (.inr j) ∘ g :=
    ev.mono (fun w hw => congrArg (fun t => f x t j) hw)
  refine ⟨contDiffAt_pi.mpr (fun j => (reg (.inr j)).congr_of_eventuallyEq (he j)),?_⟩
  intro j i
  unfold SurfaceSigns.part
  rw [(he j).fderiv_eq]
  exact sl (.inr j) i

/-- The good domain is genuinely open in the full p-dimensional input, not
just relatively regular on a rank sheet. Its complement *within the actual
sheet domain* is lower-dimensional; no continuity is claimed there. -/
theorem sheet_split [Fintype I] (un : Tameness b) {F : (I → ℝ) → Set (Space (p+1))} (hF : Format b F)
    {f : (I → ℝ) → Space (p+1) → Space n} (hf : ∀j, SliceGraph b (fun x z => f x z j)) (s : Index (p+1) n)
    {G : (I → ℝ) → Space (p+1) → Space (p+1)} (hg : ∀j, SliceGraph b (fun x v => G x v j)) (hN : 0 < N) :
    ∃ A : (I → ℝ) → Set (Space (p+1)), Format b A ∧
      (∀x, IsOpen (A x) ∧ A x ⊆ sheet F f s G x ∧ DimLE p (sheet F f s G x \ A x)) ∧
      ∀ x, (∀z∈F x, ContDiffAt ℝ N (f x) z) → ∀v ∈ A x,
        ContDiffAt ℝ N (f x ∘ G x) v ∧ ∀ j i, |SurfaceSigns.part (fun w => f x (G x w) j) v i| ≤ 1 := by
  obtain ⟨U,hU,H⟩ := generic_smooth_maps un 0 hg
  let D := sheet F f s G
  let A (x : I → ℝ) := interior (D x) ∩ U x
  have hA : Format b A := (interior_format (sheet_format hF hf s hg)).conj hU
  have op (x) : IsOpen (A x) := isOpen_interior.inter (H x).1
  have sub (x) : A x ⊆ D x := fun _ hw => interior_subset hw.1
  refine ⟨A,hA,fun x => ⟨op x,sub x,small_remainder (H x).2.1⟩,?_⟩
  intro x hx v hv
  exact sheet_regular hv (op x) (sub x) ((H x).2.2.2 _ hv.2).continuousAt hN hx

end EAC.ResultI.Count.HP.Uniform.Minor14
end
