module
public import Relative8
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local
variable {n p : ℕ} {A B : Set (Set (Space n))} {X Y Z : Set (Space n)}

theorem open_component (hr : Regular Y) (ho : RelOpen Y X) (x : Space n) :
    RelOpen Y (connectedComponentIn X x) := by
  refine ⟨(connectedComponentIn_subset X x).trans ho.1,?_⟩
  intro y hy
  have h := connectedComponentIn_subset X x hy
  rw [connectedComponentIn_eq hy]
  obtain ⟨k,U,r,hu,_,ha,hm,t,ht,rfl,hopen⟩ := hr.2 y (ho.1 h)
  have hf : Tendsto r (𝓝 t) (𝓝[Y] (r t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(ha t ht).continuousAt,mem_of_superset (hu.mem_nhds ht) hm⟩
  have hd : U ∩ r ⁻¹' X ∈ 𝓝 t := inter_mem (hu.mem_nhds ht) (hf (ho.2 _ h))
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hd
  have hp := (convex_ball t ε).isPreconnected.image r
    (ha.continuousOn.mono (hs.trans inter_subset_left))
  apply mem_of_superset (hopen _ (ball_mem_nhds t hε))
  exact hp.subset_connectedComponentIn ⟨t,mem_ball_self hε,rfl⟩
    (image_subset_iff.mpr (hs.trans inter_subset_right))

theorem enlarge (hr : Regular Y) (ho : RelOpen Y X) (hz : Z ⊆ X) (hc : IsPreconnected Z) :
    ∃ W, W ⊆ X ∧ RelOpen Y W ∧ IsPreconnected W ∧ Z ⊆ W := by
  by_cases h : Z.Nonempty
  · obtain ⟨z,hz'⟩ := h
    exact ⟨_,connectedComponentIn_subset X z,open_component hr ho z,
      isPreconnected_connectedComponentIn,hc.subset_connectedComponentIn hz' hz⟩
  exact ⟨∅,empty_subset _,⟨empty_subset _,by simp⟩,isPreconnected_empty,
    (not_nonempty_iff_eq_empty.mp h).le⟩

def images (A B : Set (Set (Space n)))
    (H : Set (Space n) → Set (Space n) → Set (Space n)) :=
  {Z | ∃ X ∈ A, ∃ Y ∈ B, Z = H X Y}

theorem family_parts (ha : Family true A) (hb : Family false B) :
    Family true (images A B core) ∧ Family true (images A B fringe) ∧
      (∀ X ∈ A, Def X) ∧ (∀ Y ∈ B, Def Y) := by
  obtain ⟨I,iI,F,G,hf,hg,hr⟩ := paired ha hb
  have h := core_form hf hg
  refine ⟨⟨I,iI,fun s => core (F s) (G s),h,?_⟩,
    ⟨I,iI,fun s => fringe (F s) (G s),(Form.conj hf hg).conj (Form.neg h),?_⟩,?_,?_⟩
  · rintro _ ⟨X,hX,Y,hY,rfl⟩
    obtain ⟨s,rfl,rfl⟩ := hr X hX Y hY
    exact ⟨s,rfl⟩
  · rintro _ ⟨X,hX,Y,hY,rfl⟩
    obtain ⟨s,rfl,rfl⟩ := hr X hX Y hY
    exact ⟨s,rfl⟩
  · obtain ⟨_,_,f,hf,h⟩ := ha
    intro X hx
    obtain ⟨s,rfl⟩ := h X hx
    exact fiber_def (F := f) hf _
  obtain ⟨_,_,g,hg,h⟩ := hb
  intro Y hy
  obtain ⟨s,rfl⟩ := h Y hy
  exact (Form.subst_input (fiber_def (F := g)
    (hg.subst_input (by simp) id (fun _ h => .var h)) s)
      id id (fun _ h => .var h))

/-- The same scalar input controls the number of relative open pieces.
The discarded family is the discontinuity locus of membership on Y,
restricted to points of the intersection. -/
theorem open_cut (u : Unary) (ha : Family true A) (hb : Family false B)
    (hr : ∀ Y ∈ B, DimLE p Y ∧ Regular Y) : OpenCut p A B := by
  classical
  obtain ⟨hi,hf,hA,hB⟩ := family_parts ha hb
  obtain ⟨l,hl⟩ := uniform_components u hi
  refine ⟨_,l,hf,?_,fun X hx Y hy => ?_⟩
  · rintro _ ⟨X,hx,Y,hy,rfl⟩
    exact fringe_lower u (hA X hx) (hB Y hy) (hr _ hy).1
  obtain ⟨Z,hZ,hcov⟩ := hl (core X Y) ⟨X,hx,Y,hy,rfl⟩
  choose W hw ho hc hsub using fun i =>
    enlarge (hr _ hy).2 (core_open X Y) (hZ i).1 (hZ i).2
  refine ⟨fringe X Y,⟨X,hx,Y,hy,rfl⟩,W,fun i =>
    ⟨fun _ h => (hw i h).1.1,ho i,hc i⟩,fun _ h => h.1.1,fun x h => ?_⟩
  by_cases hh : x ∈ core X Y
  · obtain ⟨i,he⟩ := hcov x hh
    exact Or.inr ⟨i,hsub i he⟩
  exact Or.inl ⟨h,hh⟩

end EAC.ResultI.Count.HP.Local
end
