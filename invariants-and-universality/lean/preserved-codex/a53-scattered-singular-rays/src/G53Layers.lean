import G53Scatter
import G53Boundary

/-!
Scattered layers in the countable singular orbit. Prefix equality on
the binary boundary gives finite levels and is preserved by the group.
-/

noncomputable section
namespace G53
open Set

universe u

/-- Scatteredness uses the ambient boundary topology. -/
def ScatteredSing (P : Set Sing) := Scattered (Subtype.val '' P)

variable {X : Type u} [MeasurableSpace X] [MulAction Γ X]

/-- Countably many Borel equivariant scattered layers covering the family. -/
def Layers (P : X → Set Sing) :=
  ∃ L : ℕ → X → Set Sing,
    (∀ i y, MeasurableSet {x | y ∈ L i x}) ∧
    (∀ i (g : Γ) x y, shift g y ∈ L i (g • x) ↔ y ∈ L i x) ∧
    (∀ i x, ScatteredSing (L i x)) ∧
    (∀ x y, y ∈ P x → ∃ i, y ∈ L i x)

private def cyl (n : ℕ) (y z : Sing) : Prop := pref y.val n = pref z.val n

private theorem cyl_fin (n : ℕ) (S : Set Sing)
    (h : ∀ x ∈ S, ∀ y ∈ S, cyl n x y → x = y) : S.Finite := by
  have m : ((fun y : Sing => pref y.val n) '' S).Finite := by
    apply (finite_level n).subset
    rintro _ ⟨y,_,rfl⟩
    exact pref_len _ _
  exact m.of_finite_image (fun x hx y hy e => h x hx y hy e)

private theorem cyl_iso {P : Set Sing} (sc : ScatteredSing P) (S : Set Sing)
    (sub : S ⊆ P) (ne : S.Nonempty) : ∃ y ∈ S, ∃ n, ∀ z ∈ S, cyl n y z → y = z := by
  obtain ⟨_,⟨y,hy,rfl⟩,U,op,mem,iso⟩ :=
    sc (Subtype.val '' S) (image_mono sub) (ne.image _)
  obtain ⟨n,h⟩ := cylinder_basis y.val U mem op
  exact ⟨y,hy,n,fun z hz e => Subtype.ext (iso z.val ⟨z,hz,rfl⟩ (h _ e))⟩

private theorem cyl_shift (g : Γ) (n : ℕ) (y z : Sing) :
    cyl n (perm g y) (perm g z) ↔ cyl n y z := by
  change pref (shift g y).val n = pref (shift g z).val n ↔ pref y.val n = pref z.val n
  rw [shift_pref,shift_pref,(run_injective g).eq_iff]

/-- Combining all layers up to the stage and all their slices up to the
stage gives finite sets with exact covariance and eventual pointwise coverage. -/
theorem layers_select [StandardBorelSpace X] (P : X → Set Sing) (h : Layers P) :
    ∃ A : ℕ → X → Set Sing,
      (∀ n x, (A n x).Finite) ∧
      (∀ n y, MeasurableSet {x | y ∈ A n x}) ∧
      (∀ n (g : Γ) x y, shift g y ∈ A n (g • x) ↔ y ∈ A n x) ∧
      (∀ x y, y ∈ P x → ∃ m, ∀ n ≥ m, y ∈ A n x) := by
  obtain ⟨L,mb,cov,sc,cover⟩ := h
  choose F fin meas tr incl using fun i =>
    scatter_cover cyl cyl_fin (L i) (mb i) (fun x => cyl_iso (sc i x))
  refine ⟨fun n x => ⋃ i ∈ Iic n, ⋃ j ∈ Iic n, F i j x,?_,?_,?_,?_⟩
  · exact fun n x => (finite_Iic n).biUnion fun i _ =>
      (finite_Iic n).biUnion fun j _ => fin i j x
  · intro n y
    simp only [mem_iUnion,ofPred_exists]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => meas i j y
  · intro n g x y
    have t (i j : ℕ) : shift g y ∈ F i j (g • x) ↔ y ∈ F i j x :=
      tr i j x (g • x) (perm g) (cyl_shift g) (cov i g x) y
    simp only [mem_iUnion,t]
  · intro x y hy
    obtain ⟨i,hi⟩ := cover x y hy
    obtain ⟨j,hj⟩ := incl i x y hi
    refine ⟨max i j,fun n hn => ?_⟩
    exact mem_biUnion (mem_Iic.mpr ((le_max_left i j).trans hn))
      (mem_biUnion (mem_Iic.mpr ((le_max_right i j).trans hn)) hj)

end G53
