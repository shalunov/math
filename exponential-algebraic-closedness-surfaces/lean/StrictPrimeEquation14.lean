module
public import StrictHypersurface14
public import KernelRank
@[expose] public section
noncomputable section
open Set MvPolynomial Cardinal
namespace EAC.ResultI.StrictCone
variable {n : ℕ}

def annIdeal (X : Set (Vec n)) : Ideal (MvPolynomial (Fin n) ℂ) where
  carrier := {p | ∀ x ∈ X, eval x p = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg x hx; simp [hf x hx,hg x hx]
  smul_mem' := by intro f g hg x hx; simp [smul_eq_mul,hg x hx]

theorem annPrime {X : Set (Vec n)} (hp : ClosedPrime X) : (annIdeal X).IsPrime := by
  constructor
  · intro e
    obtain ⟨x,hx⟩ := hp.1
    have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ annIdeal X := e ▸ trivial
    exact one_ne_zero ((map_one _).symm.trans (h1 x hx))
  · intro f g hfg
    exact hp.2.2 _ _ (poly_eval _) (poly_eval _) (fun x hx => (map_mul _ _ _).symm.trans (hfg x hx))

/-- An initial component in ambient dimension three is the full zero set of
one prime polynomial, not merely contained in a hypersurface. The proof
identifies its whole vanishing ideal. -/
theorem prime_equation_three {X : Set (Vec 3)} (hx : ClosedPrime X)
    (lo : AtLeast X id 2) (hi : ¬ AtLeast X id 3) :
    ∃ P : MvPolynomial (Fin 3) ℂ, Prime P ∧
      (∀ G, G ∈ annIdeal X ↔ P ∣ G) ∧ ∀ x, eval x P = 0 ↔ x ∈ X := by
  classical
  let I := annIdeal X
  have : I.IsPrime := annPrime hx
  let q := Ideal.Quotient.mkₐ ℂ I
  obtain ⟨s,hs⟩ := lo
  let b : Fin 2 → MvPolynomial (Fin 3) ℂ := fun i => MvPolynomial.X (s i)
  have eq (P : MvPolynomial (Fin 2) ℂ) : aeval (q ∘ b) P = q (rename s P) := by
    have h' : (aeval (q ∘ b)) = q.comp (rename s) := by ext j; simp [b]
    exact DFunLike.congr_fun h' P
  have ind : AlgebraicIndependent ℂ (q ∘ b) := by
    apply algebraicIndependent_iff.mpr
    intro P hP
    rw [eq] at hP
    have hz : rename s P ∈ annIdeal X := Ideal.Quotient.eq_zero_iff_mem.mp hP
    apply MvPolynomial.funext
    intro z
    simpa only [map_zero] using hs _ (poly_eval P) (fun x hX => by
      have H := hz x hX
      exact (reindex_C x s P).symm.trans H) z
  have notinj : ¬ Function.Injective q := by
    intro h
    apply hi
    refine ⟨Function.Embedding.refl _,?_⟩
    intro f hf hz y
    obtain ⟨P,hP⟩ := as_polynomial hf
    have H : P ∈ I := fun x hx' => (hP x).symm.trans (hz x hx')
    have q0 : q P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr H
    have e : P = 0 := h (q0.trans (map_zero q).symm)
    rw [hP,e,map_zero]
  obtain ⟨P,pp,hP⟩ := single_equation q b ind (by simp [MvPolynomial.trdeg_of_isDomain]; norm_num) notinj
  have principal (G : MvPolynomial (Fin 3) ℂ) : G ∈ I ↔ P ∣ G :=
    Ideal.Quotient.eq_zero_iff_mem.symm.trans (hP G)
  refine ⟨P,pp,principal,fun x => ⟨?_,(principal P).mpr dvd_rfl x⟩⟩
  intro he
  apply hx.2.1
  intro f hf hz
  obtain ⟨Q,hQ⟩ := as_polynomial hf
  have eqQ : Q ∈ I := fun z hZ => (hQ z).symm.trans (hz z hZ)
  obtain ⟨g,hg⟩ := (principal Q).mp eqQ
  rw [hQ,hg,map_mul,he,zero_mul]

end EAC.ResultI.StrictCone
end
