module
public import StrictNormalDense14
public import Frontier10
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.Normal14
variable {n : ℕ} {V : Set (Point n)}

def vanishing (V : Set (Point n)) : Ideal (MvPolynomial (Coord n) ℂ) where
  carrier := {Q | ∀ p∈V, eval (coords p) Q=0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg p hp; simp [hf p hp,hg p hp]
  smul_mem' := by intro a f hf p hp; simp [smul_eq_mul,hf p hp]

theorem vanishing_prime (hi : Irred V) : (vanishing V).IsPrime := by
  constructor
  · intro e
    obtain ⟨p,hp⟩ := hi.1
    have h1 : (1 : MvPolynomial (Coord n) ℂ)∈vanishing V := e ▸ trivial
    exact one_ne_zero ((map_one _).symm.trans (h1 p hp))
  · intro f g h
    exact hi.2 _ _ (poly_eval f) (poly_eval g) (fun p hp => (map_mul _ _ _).symm.trans (h p hp))

abbrev RegularRing (V : Set (Point n)) := MvPolynomial (Coord n) ℂ ⧸ vanishing V
def residueEval (p : Point n) (hp : p∈V) : RegularRing V →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (vanishing V) (aeval (coords p)) (fun Q hQ => hQ p hp)
def var (V : Set (Point n)) (i : Coord n) : RegularRing V := Ideal.Quotient.mk _ (X i)
def placePoint (τ : RegularRing V →ₐ[ℂ] ℂ) : Point n :=
  (fun i=>τ (var V (.inl i)),fun i=>τ (var V (.inr i)))

theorem place_eval (τ : RegularRing V →ₐ[ℂ] ℂ) (Q : MvPolynomial (Coord n) ℂ) :
    τ (Ideal.Quotient.mk _ Q) = eval (coords (placePoint τ)) Q := by
  have e : τ.comp (Ideal.Quotient.mkₐ ℂ (vanishing V)) = aeval (R := ℂ) (coords (placePoint τ)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    cases i <;> rfl
  exact DFunLike.congr_fun e Q

theorem place_actual (hc : ClosedG V) (τ : RegularRing V →ₐ[ℂ] ℂ) (ht : Torus (placePoint τ).2) :
    placePoint τ ∈ V := by
  apply hc.2 _ ht
  intro f pf vanish
  obtain ⟨Q,hQ⟩ := as_polynomial pf
  rw [hQ,← place_eval]
  have zero : Ideal.Quotient.mk (vanishing V) Q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (show Q∈vanishing V from fun p hp => (hQ _).symm.trans (vanish p hp))
  rw [zero,map_zero]

/-- A nonempty principal Zariski open in an irreducible algebraic set in the
actual complex torus chart is Euclidean-dense, including at singular points. -/
theorem principal_frequent (hc : ClosedG V) (hi : Irred V) {f : (Coord n → ℂ) → ℂ} (hf : Poly f)
    (hn : ∃ q∈V,f (coords q)≠0) {p : Point n} (hp : p∈V) :
    ∃ᶠ q in 𝓝[V] p, f (coords q)≠0 := by
  obtain ⟨P,hP⟩ := as_polynomial hf
  have _ : (vanishing V).IsPrime := vanishing_prime hi
  let z := Ideal.Quotient.mk (vanishing V)
  let a : RegularRing V := z P * ∏ i : Fin n,var V (.inr i)
  have hnz : a ≠ 0 := by
    obtain ⟨q,hq,ne⟩ := hn
    let φ := residueEval q hq
    have nz : φ a ≠ 0 := by
      rw [show φ a = eval (coords q) P * ∏ i,q.2 i by
        simp only [a,map_mul,map_prod]
        change eval (coords q) P * (∏ i, eval (coords q) (X (.inr i))) = _
        simp [coords]]
      exact mul_ne_zero ((hP _).symm ▸ ne) (Finset.prod_ne_zero_iff.mpr fun i _ => hc.1 q hq i)
    exact fun eq=>nz (eq ▸ map_zero φ)
  let τ := residueEval p hp
  obtain ⟨ω,good,lim⟩ := affine_dense τ a hnz
  let γ (j : ℕ) := placePoint (ω j)
  have data (j : ℕ) : γ j∈V ∧ f (coords (γ j))≠0 := by
    have e : ω j (z P) * ∏ i : Fin n,ω j (var V (.inr i)) ≠ 0 := by
      simpa only [a,map_mul,map_prod] using good j
    exact ⟨place_actual hc _ (fun i => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul e) i (Finset.mem_univ _)),
      (hP _).symm ▸ place_eval (ω j) P ▸ left_ne_zero_of_mul e⟩
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have orig (i : Coord n) : τ (var V i) = coords p i := MvPolynomial.eval_X (f := coords p) i
  have converge : Tendsto γ (U : Filter ℕ) (𝓝 p) := by
    change Tendsto (fun j => ((γ j).1,(γ j).2)) (U : Filter ℕ) (𝓝 (p.1,p.2))
    rw [nhds_prod_eq]
    apply Filter.Tendsto.prodMk
    · apply tendsto_pi_nhds.mpr
      intro i
      have h := lim (var V (.inl i))
      rw [orig] at h
      exact h
    · apply tendsto_pi_nhds.mpr
      intro i
      have h := lim (var V (.inr i))
      rw [orig] at h
      exact h
  have rel : Tendsto γ (U : Filter ℕ) (𝓝[V] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨converge,.of_forall fun j => (data j).1⟩
  exact ((show ∃ᶠ q in Filter.map γ (U : Filter ℕ), f (coords q)≠0 from
    frequently_map.mpr (.of_forall fun j => (data j).2))).filter_mono rel

theorem frequent_regular_of_principal (hc : ClosedG V) (hi : Irred V)
    (h : ∃ f, Principal V (RegularAt V) f) {p : Point n} (hp : p ∈ V) :
    ∃ᶠ q in 𝓝[V] p, GoodRegular V q := by
  obtain ⟨f,hf,ex,good⟩ := h
  exact (principal_frequent hc hi hf ex hp).mono (fun q hq => ⟨f,hf,hq,good⟩)
end EAC.ResultI.Normal14
end
