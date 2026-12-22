module
public import ProjectiveChartBirational15
public import ProjectiveActualPeak15
public import WeightedSurfaceDimension15
@[expose] public section
noncomputable section
open Set Cardinal Algebra
namespace EAC.ResultI.Pivot15
open Return14 Weighted15
variable {n:ℕ} {V:Set (Point n)} {D:Set (Vec n)}
theorem additive_upper {k:ℕ} (up:¬AtLeast V Prod.fst k):¬AtLeast (addClosure V) id k:=by
  rintro ⟨j,dom⟩;apply up;refine ⟨j,?_⟩
  intro f pf vanish y;exact dom f pf (fun x hx=>hx (fun z=>f (fun i=>z (j i)))
    (pf.comp _ (fun i=>Poly.x (j i))) vanish) y

theorem peak_degree (hv:Irred V) (h:InitialComponent V D) (a:Fin n) (some:∃x∈D,x a≠0)
    (up:¬AtLeast V Prod.fst 3) :
    let X:Set (Vec (n+1)):=totalChart V a
    let A:=CoordRing X
    letI:(coordIdeal X).IsPrime:=coordPrime X (physical_prime hv h a some).1
    let N:=integralClosure A (FractionRing A)
    ∀Q:Ideal N,∀_:Q.IsPrime,trdeg ℂ (Localization.AtPrime Q)≤2:=by
  let X:Set (Vec (n+1)):=totalChart V a;let A:=CoordRing X
  letI:(coordIdeal X).IsPrime:=coordPrime X (physical_prime hv h a some).1
  let Y:=addClosure V;let B:=CoordRing Y
  letI:(coordIdeal Y).IsPrime:=coordPrime Y (additive_prime hv)
  let N:=integralClosure A (FractionRing A)
  change ∀Q:Ideal N,∀_:Q.IsPrime,trdeg ℂ (Localization.AtPrime Q)≤2
  intro Q hQ
  obtain ⟨φ,fi,_,_⟩:=original_chart_injects hv h a some
  let G:FractionRing A→ₐ[ℂ]FractionRing B:=IsFractionRing.liftAlgHom fi
  let Nf:N→ₐ[ℂ]FractionRing B:=G.comp (normalizationOver ℂ A).val
  have ni:Function.Injective Nf:=G.injective.comp Subtype.val_injective
  let T:=Localization.AtPrime Q
  have nz (b:Q.primeCompl):IsUnit (Nf b):=isUnit_iff_ne_zero.mpr (fun e=>
    b.property ((ni (e.trans (map_zero _).symm)).symm ▸ Q.zero_mem))
  let f:T→ₐ[ℂ]FractionRing B:=IsLocalization.liftAlgHom nz
  have si:Function.Injective f:=by
    apply (IsLocalization.lift_injective_iff _).mpr;intro x y
    exact (IsLocalization.injective T Q.primeCompl_le_nonZeroDivisors).eq_iff.trans ni.eq_iff.symm
  have eq:trdeg ℂ (FractionRing B)=trdeg ℂ B:=by
    rw [←trdeg_add_eq ℂ B,trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic (S:=FractionRing B) (nonZeroDivisors B)),add_zero]
  exact (trdeg_le_of_injective f si).trans (eq.trans_le (coordinate_degree Y (additive_prime hv) (additive_upper up)))
end EAC.ResultI.Pivot15
end
