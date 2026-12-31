import JR.Reach

/-! Separate the bad projections by a Borel upset of finite reachability. -/
open Set Relation MeasureTheory
open InvariantsUniversality.InvariantChoice.ObservableOrder
open scoped Classical
namespace JR

variable {X Y Z : Type*} {R M : Set (X × Y)} {p : X → Z} {q : Y → Z}

/-- Translate the directed edges and separation into the pointwise cost conditions. -/
theorem tight_of_cut {W : Set Z}
    (hup : IsOrderUpset (ReflTransGen (Edge R M p q)) W)
    (hd : ∀ x y, (x,y) ∈ M \ R → p x ∈ W ∧ q y ∉ W) :
    Tight R M (p ⁻¹' W) (q ⁻¹' W) := by
  have fwd {x : X} {y : Y} (h : (x,y) ∈ R) (hx : p x ∈ W) : q y ∈ W :=
    hup hx (.single (.inl ⟨x,y,h,rfl,rfl⟩))
  have back {x : X} {y : Y} (g : (x,y) ∈ M ∩ R) (hy : q y ∈ W) : p x ∈ W :=
    hup hy (.single (.inr ⟨x,y,g,rfl,rfl⟩))
  constructor
  · intro x y
    by_cases h : (x,y) ∈ R
    · by_cases hx : p x ∈ W
      · simp [cost, bit, h, hx, fwd h hx, Set.indicator]
      · by_cases hy : q y ∈ W <;> simp [cost, bit, h, hx, hy, Set.indicator]
    · by_cases hx : p x ∈ W <;> by_cases hy : q y ∈ W <;>
        simp [cost, bit, h, hx, hy, Set.indicator]
  · intro x y hm
    by_cases h : (x,y) ∈ R
    · have he : p x ∈ W ↔ q y ∈ W := ⟨fwd h, back ⟨hm,h⟩⟩
      simp [cost, bit, h, he, Set.indicator]
    · obtain ⟨hx,hy⟩ := hd x y ⟨hm,h⟩
      simp [cost, bit, hx, hy, h, Set.indicator]

variable [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]

theorem separate (hR : AnalyticSet R) (hG : AnalyticSet (M ∩ R)) (hD : AnalyticSet (M \ R))
    (hp : Continuous p) (hq : Continuous q) (h : NoPath R M p q) :
    ∃ W : Set Z, MeasurableSet W ∧ Tight R M (p ⁻¹' W) (q ⁻¹' W) := by
  let Q := ReflTransGen (Edge R M p q)
  let U := (fun z : X × Y => p z.1) '' (M \ R)
  let V := (fun z : X × Y => q z.2) '' (M \ R)
  have hu : AnalyticSet U := hD.image_of_continuous (hp.comp continuous_fst)
  have hv : AnalyticSet V := hD.image_of_continuous (hq.comp continuous_snd)
  have hn : ∀ u ∈ U, ∀ v ∈ V, ¬ Q u v := by
    rintro _ ⟨⟨a,b⟩, hab, rfl⟩ _ ⟨⟨e,d⟩, hed, rfl⟩
    exact h a b e d hab hed
  obtain ⟨W, hm, hU, hV, hW⟩ := analytic_preorder_borel_upset_separator
    Q (fun _ => .refl) (fun h₁ h₂ => h₁.trans h₂)
    (analytic_reach (analytic_edge hR hG hp hq)) U V hu hv hn
  refine ⟨W, hm, tight_of_cut hW ?_⟩
  intro x y hxy
  exact ⟨hU ⟨(x,y),hxy,rfl⟩, fun hmem => disjoint_left.mp hV hmem ⟨(x,y),hxy,rfl⟩⟩

end JR
