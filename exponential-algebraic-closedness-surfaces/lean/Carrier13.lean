module
public import Dilations13
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Uniform
variable {n : ℕ} {A : Set (Set (Space n))}

/-- The scale and the entire array of coefficients are quantified after the count.
    Subsets can include additional restrictions from the log language. -/
theorem carrier_images {d : ℕ} (h : ∀ X ∈ A, ∃ Y ∈ carriers n 1 d, X ⊆ Y) (w : ℕ) :
    ImageCharts 1 (order 1 w) A (powers (p := 1) (b := side 1 w)) := by
  have hd : ∀ Y ∈ carriers n 1 d, DimLE 1 Y := by
    rintro _ ⟨C,hC,rfl⟩
    exact carrier_dim hC
  obtain ⟨K,hK⟩ := scaled_semialgebraic (family_carriers n 1 d) hd w
  refine ⟨K,fun X hx H => ?_⟩
  obtain ⟨Y,hy,sub⟩ := h _ hx
  obtain ⟨g,hg,he⟩ := hK _ hy H
  exact ⟨g,hg,fun x hX => he x (sub hX)⟩

/-- At the original height N^w this yields at most K*N simultaneous cuts.
    The fixed formula can have arbitrary real coefficients. -/
theorem curve_cuts (h : Family false A) (hd : ∀ X ∈ A, DimLE 1 X) (w : ℕ) :
    ∃ K : ℕ, ∀ N : ℕ, threshold 1 w ≤ N → ∀ X ∈ A,
      ∃ Y : Fin K × Fin N → Set (Space n),
        (∀ i, Y i ∈ carriers n 1 (side 1 w)) ∧
        ∀ x ∈ X, boundedInteger N w x → ∃ i, x ∈ Y i := by
  obtain ⟨K,hK⟩ := cover_family (w := w) (p := 1) (scaled_semialgebraic h hd w)
  refine ⟨K,fun N hn X hx => ?_⟩
  obtain ⟨Y,hY,he⟩ := hK N hn X hx
  refine ⟨fun z => Y (z.1, fun _ => z.2),fun z => hY _,?_⟩
  intro x hX hb
  obtain ⟨⟨i,j⟩,hj⟩ := he x hX hb
  have ej : (fun _ : Fin 1 => j 0) = j := funext fun k => congrArg j (Subsingleton.elim _ _)
  exact ⟨(i,j 0),by simpa only [ej] using hj⟩
end EAC.ResultI.Count.HP.Uniform
end
