module
public import StrictInitial14

@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI.StrictInitial

variable {n d : ℕ} {V : Set (Point n)}

private def deg (a : Fin d →₀ ℕ) : ℕ := ∑ i, a i
private def height (P : MvPolynomial (Fin d) ℂ) : ℕ := P.support.sup deg

private def lead (P : MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin d) ℂ :=
  ⟨P.coeff.filter (fun a => deg a = height P)⟩

private theorem lead_ne {P : MvPolynomial (Fin d) ℂ} (h : P ≠ 0) : lead P ≠ 0 := by
  obtain ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.mpr h) deg
  have hd : deg m = height P := he.symm
  have hin : m ∈ (lead P).support :=
    Finset.mem_filter.mpr ⟨hm,hd⟩
  exact MvPolynomial.support_nonempty.mp ⟨m,hin⟩

private def homog (P : MvPolynomial (Fin d) ℂ) (t : ℂ) (x : Vec d) : ℂ :=
  ∑ a ∈ P.support, t^(height P - deg a) * P.coeff a * ∏ i, x i ^ a i

private theorem homog_scaled (P : MvPolynomial (Fin d) ℂ) (t : ℂ) (x : Vec d) :
    homog P t (t • x) = t ^ height P * eval x P := by
  classical
  rw [homog,eval_eq',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hd : deg a ≤ height P := Finset.le_sup (f := deg) ha
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  change t^(height P - deg a) * P.coeff a * (t^deg a * ∏ i, x i ^ a i) = _
  rw [show t^(height P-deg a) * P.coeff a * (t^deg a * ∏ i, x i ^ a i) =
    (t^(height P - deg a) * t^deg a) * (P.coeff a * ∏ i, x i ^ a i) by ring,
    ← pow_add,Nat.sub_add_cancel hd]

private theorem homog_zero (P : MvPolynomial (Fin d) ℂ) (x : Vec d) :
    homog P 0 x = eval x (lead P) := by
  classical
  rw [homog,eval_eq']
  change _ = ∑ a ∈ P.support.filter (fun a => deg a = height P),
    (P.coeff.filter (fun a => deg a = height P)) a * ∏ i, x i ^ a i
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  have hd : deg a ≤ height P := Finset.le_sup (f := deg) ha
  by_cases eq : deg a = height P
  · simp [eq]
  · have hp : height P - deg a ≠ 0 := by omega
    simp [eq,hp]

/-- Homogenizing any relation in a fixed set of coordinates produces its
nonzero highest-degree equation on the special fibre, in the same coordinates.
No equidimensionality, irreducibility or flatness is assumed here. -/
theorem project_of_infinity (s : Fin d → Fin n)
    (hit : Dominant (infinity V) (fun x i => x (s i))) :
    Dominant V (fun p i => p.1 (s i)) := by
  classical
  intro f hf hzero y
  obtain ⟨P,hP⟩ := as_polynomial hf
  by_contra hne
  have hn : P ≠ 0 := fun e => hne (by rw [hP,e,map_zero])
  apply lead_ne hn
  apply MvPolynomial.funext
  intro z
  rw [map_zero]
  apply hit _ (poly_eval (lead P))
  intro x hx
  rw [← homog_zero]
  let F (y : Option (Fin n) → ℂ) := homog P (y none) (fun i => y (some (s i)))
  have hF : Poly F := by
    apply Poly.finsum P.support
    intro a
    apply Poly.mul
    · exact ((Poly.x none).pow _).mul (Poly.c _)
    · exact Poly.finprod Finset.univ _ (fun i => (Poly.x (some (s i))).pow (a i))
  apply hx F hF
  intro t ht p hp
  change homog P t (t • fun i => p.1 (s i)) = 0
  rw [homog_scaled,← hP,hzero p hp,mul_zero]

theorem fiber_rank_le (h : AtLeast (infinity V) id d) : AtLeast V Prod.fst d := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s, project_of_infinity s hs⟩

/-- For the original strict-surface selector, the sole remaining ordinary
initial-component input is the dimension *lower* bound on the special fibre. -/
theorem initial_of_fiber_lower (s : Surface V) (lo : AtLeast (infinity V) id 2) :
    ∃ X, InitialComponent V X :=
  initial_of_dimension lo (fun h => s.2.2.2 (fiber_rank_le h))

theorem initialExists_iff_fiber_lower : InitialExists ↔
    ∀ {n : ℕ} {V : Set (Point n)}, Surface V → Strict V → AtLeast (infinity V) id 2 := by
  constructor
  · intro h n V s st
    obtain ⟨X,hsub,_,_,lo,_,_⟩ := h s st
    exact lower_mono hsub lo
  · intro h n V s st
    exact initial_of_fiber_lower s (h s st)

end EAC.ResultI.StrictInitial
end
