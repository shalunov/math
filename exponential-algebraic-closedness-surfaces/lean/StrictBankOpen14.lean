module
public import StrictImaginaryIdentity14
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {X : Set (Vec n)} {A : Rows 2 n}

theorem imaginary_avoids_open {P : BasePoly} (pn : P ≠ 0) (U : Set (Fin 2 → ℝ))
    (op : IsOpen U) (un : U.Nonempty) :
    ∃ v ∈ U, eval (imaginaryBase v) P ≠ 0 := by
  by_contra! none
  obtain ⟨v,vin⟩ := un
  have loc := imaginary_identity_germ v (polynomial_analytic P (imaginaryBase v))
    (mem_of_superset (op.mem_nhds vin) (fun t ht => none t ht))
  have an : AnalyticOnNhd ℂ (fun x : Vec 2 => eval x P) univ := fun z _ => polynomial_analytic P z
  apply pn
  apply MvPolynomial.funext
  intro x
  simpa only [map_zero] using an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (mem_univ (imaginaryBase v)) loc (mem_univ x)

theorem simple_fibre_in_open (p : Fin n → Polynomial BasePoly) (ir : ∀ j, Irreducible (p j))
    (degree : ∀ j, (p j).natDegree ≠ 0) (U : Set (Fin 2 → ℝ)) (uo : IsOpen U) (un : U.Nonempty) :
    ∃ v ∈ U, ∀ j, let f := (p j).map (eval (imaginaryBase v))
      f.natDegree = (p j).natDegree ∧ ∀ z, f.eval z = 0 → f.derivative.eval z ≠ 0 := by
  classical
  choose D hn a b bez using fun j => discriminant_denominator (p j) (ir j) (degree j)
  let disc := ∏ j, (D j * (p j).leadingCoeff)
  have nz : disc ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ =>
    mul_ne_zero (hn j) (Polynomial.leadingCoeff_ne_zero.mpr (ir j).ne_zero))
  obtain ⟨v,vin,good⟩ := imaginary_avoids_open nz U uo un
  let μ := eval (imaginaryBase v)
  have eq (j : Fin n) : μ (D j) * μ (p j).leadingCoeff ≠ 0 := by
    have H : ∏ j, μ (D j*(p j).leadingCoeff) ≠ 0 := by rwa [← map_prod]
    simpa only [map_mul] using (Finset.prod_ne_zero_iff.mp H j (Finset.mem_univ j))
  refine ⟨v,vin,fun j => ⟨Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (right_ne_zero_of_mul (eq j)),?_⟩⟩
  intro z hr hd
  have H := congrArg (fun f : Polynomial BasePoly => (f.map μ).eval z) (bez j)
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,← Polynomial.derivative_map] at H
  change _ * ((p j).map μ).eval z + _ * ((p j).map μ).derivative.eval z = μ (D j) at H
  rw [hr,hd] at H
  exact left_ne_zero_of_mul (eq j) (by simpa using H.symm)


theorem sheet_bank_in_open (hx : ClosedPrime X) (dim : ¬AtLeast X id 3)
    (dom : Dominant X (addMap A)) (U : Set (Fin 2 → ℝ)) (uo : IsOpen U) (un : U.Nonempty) :
    ∃ v ∈ U, ∃ r > (0:ℝ), ∃ (J : Type) (_ : Finite J) (s : J → Vec 2 → Vec n),
      (∀ i, AnalyticOnNhd ℂ (s i) (ball (imaginaryBase v) r)) ∧
      (∀ y ∈ ball (imaginaryBase v) r, Function.Injective (fun i => s i y)) ∧
      ∀ x ∈ X, addMap A x ∈ ball (imaginaryBase v) r → ∃ i, s i (addMap A x) = x := by
  classical
  choose p hp pn he using coordinate_vertical_prime hx dim A dom
  obtain ⟨v,vin,hv⟩ := simple_fibre_in_open p hp pn U uo un
  let u := imaginaryBase v
  choose J g base localg using fun j => local_root_bank (p j) u (pn j) (hv j).1 (hv j).2
  let Label := ∀ j, ↥(J j)
  let s (i : Label) (y : Vec 2) : Vec n := fun j => g j (i j) y
  have local' : ∀ᶠ y in 𝓝 u, (∀ i : Label, AnalyticAt ℂ (s i) y) ∧
      Function.Injective (fun i => s i y) ∧
      ∀ x ∈ X, addMap A x = y → ∃ i : Label, s i y = x := by
    filter_upwards [eventually_all.mpr localg] with y loc
    refine ⟨fun i => AnalyticAt.pi fun j => (loc j).1 (i j),?_,?_⟩
    · intro i k eq
      exact funext fun j => (loc j).2.1 (congrFun eq j)
    · intro x xh eq
      have pick (j : Fin n) : ∃ i : ↥(J j), g j i y = x j :=
        ((loc j).2.2 (x j)).mp (eq ▸ he j x xh)
      choose i hi using pick
      exact ⟨i,funext hi⟩
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp local'
  let B := Metric.ball u r
  have ub : u ∈ B := Metric.mem_ball_self hr
  exact ⟨v,vin,r,hr,Label,inferInstance,s,(fun i y hy => (sub hy).1 i),
    (fun y hy => (sub hy).2.1),(fun x xh hb => (sub hb).2.2 x xh rfl)⟩

end EAC.ResultI.StrictCone
end
