module
public import CoefficientJet14
public import PolynomialCoefficient14
public import SurfaceGraphGate14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo

def polyHeight {d : ℕ} (c : Fin d → Fin d → ℝ) (x y : ℝ) : ℝ :=
  ∑ i, ∑ j, c i j * x^i.val * y^j.val

/-- Polynomial combinations of two arbitrary, possibly non-independent,
    bounded chart coordinates, with uniform degree and coefficient control. -/
theorem compose_poly_jet (d p r M B : ℕ) :
    ∃ C : ℕ, ∀ {f g : Space p → ℝ}, JetBound r B f → JetBound r B g →
      ∀ c : Fin d → Fin d → ℝ, (∀ i j, |c i j| ≤ M) →
      (∀ u, cube u → |polyHeight c (f u) (g u)| ≤ 1) →
      JetBound r C (fun u => polyHeight c (f u) (g u)) := by
  choose c hc using fun i : Fin d => product_jet (Finset.range i.val) B r p
  obtain ⟨T,hT⟩ := Finite.bddAbove_range c
  let A := 2^(p*r)*(T*T)
  let I := Fin d × Fin d
  refine ⟨Fintype.card I * (M*A),?_⟩
  intro f g hf hg v hv ho
  have powjet {a : Space p → ℝ} (ha : JetBound r B a) (i : Fin d) :
      JetBound r T (fun u => a u ^ i.val) := by
    simpa using (hc i (fun _ => a) (fun _ => ha)).mono (hT (mem_range_self i))
  let F := fun (i : I) (u : Space p) => f u ^ i.1.val * g u ^ i.2.val
  have hF (i : I) : JetBound r A (F i) := (powjet hf i.1).mul (powjet hg i.2)
  have e (u : Space p) : (∑ i : I, v i.1 i.2 * F i u) = polyHeight v (f u) (g u) := by
    rw [Fintype.sum_prod_type]
    simp only [F,polyHeight,mul_assoc]
  simpa only [e] using real_sum_jet (fun i : I => v i.1 i.2) (fun i => hv _ _) hF
    (fun u hu => (e u).symm ▸ ho u hu)

theorem square_poly_jet (d r : ℕ) :
    ∃ C : ℕ, ∀ c : Fin d → Fin d → ℝ,
      (∀ u : Space 2, cube u → |polyHeight c (u 0) (u 1)| ≤ 1) →
      JetBound r C (fun u : Space 2 => polyHeight c (u 0) (u 1)) := by
  obtain ⟨B,hB⟩ := coeff_bound_on_unit_square d
  obtain ⟨C,hC⟩ := jet_of_coeff_bound d r B
  refine ⟨C,fun c hv => hC c (hB c ?_) hv⟩
  intro x y hx hy
  have hxy : cube (![x,y] : Space 2) := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  exact hv ![x,y] hxy

end EAC.ResultI.Count.HP.Geo
namespace EAC.ResultI.Count.HP.Uniform.SurfaceCount
open Geo Product14

/-- A discharged subclass of GraphGate: all closed-square-bounded fixed-bidegree
    polynomial graph families, with no coefficient-size or smoothness assumption.
    The 3×3 faces include all four edges and all four corners, not only the interior. -/
theorem polynomial_graph_gate {I : Type} (d r : ℕ) :
    ∃ C : ℕ, ∀ (g : (I → ℝ) → Space 2 → ℝ),
      (∀ x, ∃ c : Fin d → Fin d → ℝ, ∀ u, inBox u → g x u = polyHeight c (u 0) (u 1)) →
      (∀ x u, inBox u → |g x u| ≤ 1) →
      ∀ x, cover 2 r 9 C (clippedGraph g x) := by
  classical
  obtain ⟨B,hB⟩ := coeff_bound_on_unit_square d
  obtain ⟨L,hL⟩ := compose_poly_jet d 2 r B 2
  refine ⟨max L 2,?_⟩
  intro g hpoly hb x
  obtain ⟨c,hc⟩ := hpoly x
  have coef := hB c (by
    intro a b ha hb'
    let z : Space 2 := ![a,b]
    have hz : inBox z := by
      intro i
      fin_cases i
      · exact (abs_of_pos ha.1).symm ▸ ha.2.le
      · exact (abs_of_pos hb'.1).symm ▸ hb'.2.le
    have H := hb x z hz
    rw [hc z hz] at H
    exact H)
  let J := Fin 2 → Option Bool
  have hcard : Fintype.card J = 9 := by decide
  let e : J ≃ Fin 9 := (Fintype.equivFin J).trans (finCongr hcard)
  let φ := fun (i : J) (u : Space 2) j => face (i j) (u j)
  have jetφ (i : J) (j : Fin 2) : JetBound r 2 (fun u : Space 2 => φ i u j) := face_bound r j (i j)
  have boxφ (i : J) (u : Space 2) (hu : cube u) : inBox (φ i u) :=
    fun j => (jetφ i j).1 u hu
  let G := fun (i : J) (u : Space 2) => Local.put
    (polyHeight c (φ i u 0) (φ i u 1)) (φ i u)
  refine ⟨fun i => G (e.symm i),?_,?_⟩
  · intro j k
    cases k using Fin.cases with
    | zero =>
      refine (hL (jetφ _ 0) (jetφ _ 1) c coef ?_).mono (Nat.le_max_left _ _)
      intro u hu
      rw [← hc _ (boxφ _ _ hu)]
      exact hb _ _ (boxφ _ _ hu)
    | succ k => exact (jetφ _ k).mono (Nat.le_max_right _ _)
  intro z hz
  have tailBox : inBox (Fin.tail z) := fun j => hz.1 j.succ
  choose i t ht he using fun j => face_onto (tailBox j)
  have hφ : φ i t = Fin.tail z := funext he
  refine ⟨e i,t,ht,?_⟩
  change G (e.symm (e i)) t = z
  rw [e.symm_apply_apply]
  change Local.put (polyHeight c (φ i t 0) (φ i t 1)) (φ i t) = z
  rw [hφ,← hc _ tailBox,hz.2]
  exact Fin.cons_self_tail z

end EAC.ResultI.Count.HP.Uniform.SurfaceCount
end
