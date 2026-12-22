module
public import WeightedGeneratedChart15
@[expose] public section
noncomputable section
open Set Polynomial
namespace EAC.ResultI.Weighted15
open Return14
variable {n:ℕ} {J:Type}

def specializeTotal (Y:Set (Vec n)) (y:Vec n) (hy:y∈Y) (t:ℂ) :
    Polynomial (CoordRing Y)→ₐ[ℂ]ℂ :=
  (Polynomial.aeval t).comp (Polynomial.mapAlgHom (atPoint Y y hy))

theorem physical_points_separate (Y:Set (Vec n)) (f:Polynomial (CoordRing Y)) :
    f=0 ↔ ∀y,∀hy:y∈Y,∀t:ℂ,t≠0→specializeTotal Y y hy t f=0 := by
  constructor
  · rintro rfl; simp
  · intro h
    ext m
    rw [coeff_zero]
    apply points_separate
    intro y hy
    let g:=Polynomial.mapAlgHom (atPoint Y y hy) f
    have eq : g=0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply (Set.finite_singleton (0:ℂ)).infinite_compl.mono
      intro t hn
      change g.eval t=0
      exact h y hy t hn
    exact (Polynomial.coeff_mapAlgHom_apply _ f m).symm.trans ((congrArg (fun p:Polynomial ℂ=>p.coeff m) eq).trans (coeff_zero _))

/-- The equations of the actual algebraic total closure, not a formal surrogate:
a polynomial vanishes on the points with any nonzero complex physical time t
iff it is in the kernel of the evaluated coordinate family in C(Y)(t). -/
theorem scaled_total_ideal {S:Type} [CommRing S] [Algebra ℂ S]
    (Y:Set (Vec n)) (x:J→Polynomial (CoordRing Y))
    (i:Polynomial (CoordRing Y)→ₐ[ℂ]S) (inj:Function.Injective i) (p:MvPolynomial J ℂ) :
    MvPolynomial.aeval (R:=ℂ) (i ∘ x) p=0 ↔
    ∀y,∀hy:y∈Y,∀t:ℂ,t≠0 →
      MvPolynomial.eval (fun j=>specializeTotal Y y hy t (x j)) p=0 := by
  change MvPolynomial.aeval (R:=ℂ) (fun j=>i (x j)) p=0 ↔ _
  rw [← MvPolynomial.comp_aeval_apply x i p,map_eq_zero_iff i inj,physical_points_separate]
  change (∀ y, ∀ hy:y∈Y, ∀t:ℂ, t≠0 → specializeTotal Y y hy t (MvPolynomial.aeval x p)=0) ↔ _
  have e (y) (hy:y∈Y) (t:ℂ) : specializeTotal Y y hy t (MvPolynomial.aeval x p)=
      MvPolynomial.eval (fun j=>specializeTotal Y y hy t (x j)) p :=
    (MvPolynomial.comp_aeval_apply x (specializeTotal Y y hy t) p).trans rfl
  simp only [e]

end EAC.ResultI.Weighted15
end
