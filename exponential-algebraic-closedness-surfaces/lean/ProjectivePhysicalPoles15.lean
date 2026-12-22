module
public import ProjectiveBoundaryPull15
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Pivot15
open Return14 StrictInitial
variable {n:ℕ} {V:Set (Point n)} {D:Set (Vec n)}
variable {R:Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K:Type} [Field K] [Algebra R K] [IsFractionRing R K]
/-- Pole order as a property of the actual meromorphic function, not of a
chosen numerator. Zero is deliberately excluded. -/
def HasPole (R:Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K:Type} [Field K] [Algebra R K] (x:K) (l:ℤ):Prop:=
  ∃p q:R,∃a b:ℕ, IsDiscreteValuationRing.addVal R p=a ∧ IsDiscreteValuationRing.addVal R q=b ∧
    x=algebraMap R K p/algebraMap R K q ∧ l=(b:ℤ)-a
theorem val_ne_zero {x:R} {a:ℕ} (h:IsDiscreteValuationRing.addVal R x=a):x≠0:=by
  rintro rfl;exact ENat.top_ne_coe _ ((IsDiscreteValuationRing.addVal_zero (R:=R)).symm.trans h)
theorem pole_unique {x:K} {l m:ℤ} (hl:HasPole R x l) (hm:HasPole R x m):l=m:=by
  obtain ⟨p,q,a,b,hp,hq,rfl,rfl⟩:=hl
  obtain ⟨s,t,c,e,hs,ht,eq,rfl⟩:=hm
  have inj:=IsFractionRing.injective R K
  have qn:algebraMap R K q ≠0:=fun hz=>val_ne_zero hq (inj (hz.trans (map_zero _).symm))
  have tn:algebraMap R K t ≠0:=fun hz=>val_ne_zero ht (inj (hz.trans (map_zero _).symm))
  have cr:p*t=s*q:=inj (by simpa only [map_mul] using (div_eq_div_iff qn tn).mp eq)
  have cv:=congrArg (IsDiscreteValuationRing.addVal R) cr
  simp only [IsDiscreteValuationRing.addVal_mul,hp,hq,hs,ht,←Nat.cast_add] at cv
  have xy:a+e=c+b:=by exact_mod_cast cv
  omega

/-- Pulling a dense section into its genuine divisor residue field preserves
the transcendental projective ratio. The residue-field embedding is not chosen
by choosing an arbitrary closed point of the divisor. -/
theorem pulled_direction {L:Type} [Field L] [Algebra ℂ L] (H:InitialComponent V D)
    (a:Fin n) (some:∃x∈D,x a≠0) (ι:CoordRing (StrictInitial.chart D a)→ₐ[ℂ]L) (inj:Function.Injective ι):
    let u:=fun j=>ι (variableAt (StrictInitial.chart D a) j)
    u a=1 ∧ ∃b,u b≠0 ∧ Transcendental ℂ (u b/u a) := by
  let Y:=StrictInitial.chart D a
  letI:(coordIdeal Y).IsPrime:=coordPrime Y (chart_prime H.2.1 H.2.2.2.2.2 a some)
  let f:FractionRing (CoordRing Y)→ₐ[ℂ]L:=IsFractionRing.liftAlgHom inj
  have val (x:CoordRing Y):f (algebraMap _ _ x)=ι x:=IsFractionRing.lift_algebraMap inj x
  obtain ⟨ha,b,hb,ht⟩:=generic_direction H a some
  change algebraMap (CoordRing Y) (FractionRing (CoordRing Y)) (variableAt Y a)=1 at ha
  have ea:ι (variableAt Y a)=1:=(val _).symm.trans ((congrArg f ha).trans (map_one f))
  refine ⟨ea,b,?_,?_⟩
  · change ι (variableAt Y b)≠0;rw [←val]; exact fun e=>hb (f.injective (e.trans (map_zero _).symm))
  · change Transcendental ℂ (ι (variableAt Y b)/ι (variableAt Y a))
    rw [←val,←val,←map_div₀];exact fun alg=>ht ((isAlgebraic_algHom_iff f f.injective).mp alg)

theorem residue_kills {L:Type} [Field L] [Algebra ℂ L] (Y:Set (Vec n))
    (ι:CoordRing Y→ₐ[ℂ]L) (row:Fin n→ℤ)
    (kill:∀y∈Y,∑j,(row j:ℂ)*y j=0):∑j,(row j:L)*ι (variableAt Y j)=0:=by
  have rel:(∑j,(row j:CoordRing Y)*variableAt Y j)=0:=by
    apply points_separate;intro y hy
    simpa only [map_sum,map_mul,map_intCast,atPoint_var] using kill y hy
  simpa only [map_sum,map_mul,map_intCast,map_zero] using congrArg ι rel

theorem physical_poles (u:Fin n→R) (a:Fin n) (unit:u a=1) (s:R) (l:ℕ)
    (ord:IsDiscreteValuationRing.addVal R s=l) (lp:0<l):
    let x:=fun j=>algebraMap R K (u j)/algebraMap R K s
    HasPole R (x a) l ∧ (∀j,x j=0 ∨ ∃m≤(l:ℤ),HasPole R (x j) m) ∧
      ∀row:Fin n→ℤ,(∑j,(row j:IsLocalRing.ResidueField R)*IsLocalRing.residue R (u j)=0)→
        (∑j,(row j:K)*x j)=0 ∨ ∃m<(l:ℤ), HasPole R (∑j,(row j:K)*x j) m := by
  let x:=fun j=>algebraMap R K (u j)/algebraMap R K s
  refine ⟨⟨u a,s,0,l,by simp [unit,IsDiscreteValuationRing.addVal_one],ord,rfl,by simp⟩,?_,?_⟩
  · intro j;by_cases hz:u j=0
    · left;simp [hz]
    obtain ⟨v,hv⟩:=ENat.ne_top_iff_exists.mp (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hz)
    exact Or.inr ⟨(l:ℤ)-v,by omega,_,_,v,l,hv.symm,ord,rfl,rfl⟩
  intro row kill
  have eq:(∑j,(row j:K)*x j)=algebraMap R K (numerator u row)/algebraMap R K s:=by
    simp [x,numerator,Finset.sum_div,mul_div_assoc]
  change (∑j,(row j:K)*x j)=0 ∨ _
  rw [eq]
  obtain hz|⟨v,hv,vp⟩:=(pole_budget u a unit s l ord lp).2.2 row kill
  · left;simp [hz]
  exact Or.inr ⟨_,vp,_,_,v,l,hv,ord,rfl,rfl⟩
end EAC.ResultI.Pivot15
end
