module
public import StrictBiChartLocus16
public import ProjectiveChartBirational15
@[expose] public section
noncomputable section
open Set MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.BiProjective16
open Return14 StrictInitial
variable {n m:ℕ}

def headV {L:Type} [One L](x:Fin n→L):Fin (n+1)→L:=Fin.cons 1 x
def blockV {L:Type} [CommRing L](B:Rows m n)(x:Fin n→L):Fin m→L:=fun i=>∑j,(B i j:L)*x j
theorem headV_map {A T:Type} [CommRing A] [CommRing T] (f:A→+*T)(v:Fin n→A)(i):
    f (headV v i)=headV (f∘v) i:=by cases i using Fin.cases <;> first |exact map_one _|rfl
theorem blockV_map {A T:Type} [CommRing A] [CommRing T] (f:A→+*T)(B:Rows m n)(v:Fin n→A)(i):
    f (blockV B v i)=blockV B (f∘v) i:=by simp [blockV]
def joinV {L:Type} (x:Fin (n+1)→L)(y:Fin (m+1)→L):J n m→L:=Sum.elim x y ∘ finSumFinEquiv.symm
theorem joinF {L:Type} (x:Fin (n+1)→L)(y:Fin (m+1)→L)(i):joinV x y (fastSlot i)=x i:=by change Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv _))=_;rw [Equiv.symm_apply_apply];rfl
theorem joinS {L:Type} (x:Fin (n+1)→L)(y:Fin (m+1)→L)(i):joinV x y (slowSlot i)=y i:=by change Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv _))=_;rw [Equiv.symm_apply_apply];rfl

theorem chart_injects (S:Set (Vec n))(pr:ClosedPrime S)(B:Rows m n)(a:Fin (n+1))(b:Fin (m+1))(lt:(live S B a b).Nonempty):
    letI:(coordIdeal S).IsPrime:=coordPrime S pr
    let R:=CoordRing S;let F:=FractionRing R;let Y:=model S B a b
    let x:=fun i=>algebraMap R F (variableAt S i)
    ∃f:CoordRing Y→ₐ[ℂ]F,Function.Injective f ∧
      (∀i,f (variableAt Y (fastSlot i))=headV x i/headV x a) ∧
      (∀i,f (variableAt Y (slowSlot i))=headV (blockV B x) i/headV (blockV B x) b):=by
  classical
  letI:(coordIdeal S).IsPrime:=coordPrime S pr
  let R:=CoordRing S;let F:=FractionRing R;let Y:=model S B a b
  letI:Algebra.FiniteType ℂ R:=Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ _) (Ideal.Quotient.mkₐ_surjective ℂ _)
  let v:=variableAt S;let A:=headV v;let C:=headV (blockV B v)
  let d:=A a*C b
  have evalF (ω:R→ₐ[ℂ]ℂ)(i):ω (A i)=hom (ω∘v) i:=headV_map _ _ _
  have evalS (ω:R→ₐ[ℂ]ℂ)(i):ω (C i)=hom (addMap B (ω∘v)) i:=by
    rw [show ω (C i)=headV (ω∘blockV B v) i from headV_map _ _ _]
    exact congrArg (fun z=>headV z i) (funext (fun j=>blockV_map ω.toRingHom B v j))
  obtain ⟨x₀,h₀⟩:=lt;have h0:=(live_iff S B a b x₀).mp h₀
  have dv:d≠0:=by
    let ω:=atPoint S x₀ h0.1
    have ev:ω∘v=x₀:=funext (atPoint_var S x₀ h0.1)
    have qq:ω d≠0:=by change ω (A a*C b)≠0;rw [map_mul,evalF,evalS,ev];exact mul_ne_zero h0.2.1 h0.2.2
    intro z;apply qq;rw [z,map_zero]
  let L:=Localization.Away d
  letI:IsDomain L:=IsLocalization.isDomain_of_le_nonZeroDivisors L (powers_le_nonZeroDivisors_of_noZeroDivisors dv)
  letI:Algebra.FiniteType ℂ L:=inferInstanceAs (Algebra.FiniteType ℂ (Localization.Away d))
  let η:=IsScalarTower.toAlgHom ℂ R L
  let t:L:=IsLocalization.Away.invSelf d
  let u:=joinV (fun i=>η (A i)*η (C b)*t) (fun i=>η (C i)*η (A a)*t)
  have one:η d*t=1:=IsLocalization.Away.mul_invSelf d
  have place (τ:L→ₐ[ℂ]ℂ):
      let ω:=τ.comp η;let x:=ω∘v
      x∈live S B a b ∧ (τ∘u)=chart a b (graphPoint B x):=by
    let ω:=τ.comp η;let x:=ω∘v
    have eq:hom x a*hom (addMap B x) b*τ t=1:=by
      have h:=congrArg τ one;rw [map_mul,map_one] at h;change ω (A a*C b)*τ t=1 at h;rwa [map_mul,evalF,evalS] at h
    have nz:=mul_ne_zero_iff.mp (left_ne_zero_of_mul_eq_one eq)
    have hx:x∈live S B a b:=(live_iff ..).mpr ⟨coord_place_actual S pr ω,nz⟩
    refine ⟨hx,?_⟩;rw [chart_aff S B hx]
    funext j;obtain ⟨j,rfl⟩:=finSumFinEquiv.surjective j
    cases j with
    | inl j=>
      change τ (u (fastSlot j))=pack _ _ (fastSlot j)
      rw [show u (fastSlot j)=_ from joinF ..,pack_fast]
      change τ (η (A j)*η (C b)*t)=hom x j/hom x a
      rw [map_mul,map_mul];change ω (A j)*ω (C b)*τ t=_
      rw [evalF,evalS];apply (eq_div_iff nz.1).mpr;linear_combination (hom x j)*eq
    | inr j=>
      change τ (u (slowSlot j))=pack _ _ (slowSlot j)
      rw [show u (slowSlot j)=_ from joinS ..,pack_slow]
      change τ (η (C j)*η (A a)*t)=hom (addMap B x) j/hom (addMap B x) b
      rw [map_mul,map_mul];change ω (C j)*ω (A a)*τ t=_
      rw [evalF,evalS];apply (eq_div_iff nz.2).mpr;linear_combination (hom (addMap B x) j)*eq
  have image:(fun τ:L→ₐ[ℂ]ℂ=>τ∘u) '' Set.univ=affine S B a b:=by
    ext x;constructor
    · rintro ⟨τ,_,rfl⟩;exact ⟨_,(place τ).1,(place τ).2.symm⟩
    · rintro ⟨y,hy,rfl⟩;have h:=(live_iff ..).mp hy
      let ω:=atPoint S y h.1
      have ev:ω∘v=y:=funext (atPoint_var S y h.1)
      have nzd:IsUnit (ω d):=by apply isUnit_iff_ne_zero.mpr;change ω (A a*C b)≠0;rw [map_mul,evalF,evalS,ev];exact mul_ne_zero h.2.1 h.2.2
      let τ:L→ₐ[ℂ]ℂ:=IsLocalization.Away.liftAlgHom d nzd
      have ey:(τ.comp η)∘v=y:=funext (fun j=>(IsLocalization.Away.lift_eq d nzd (v j)).trans (atPoint_var S y h.1 j))
      exact ⟨τ,trivial,(place τ).2.trans (congrArg (chart a b∘graphPoint B) ey)⟩
  have desc:Y=hull ((fun τ:L→ₐ[ℂ]ℂ=>τ∘u) '' Set.univ):=by rw [image];rfl
  obtain ⟨G,gi,vr⟩:=Pivot15.dominant_pullback (Y:=Y) u Set.univ (fun h van=>by by_contra nz;obtain ⟨θ,hθ⟩:=affine_nonzero_place L h nz;exact hθ (van θ trivial))
    (fun τ _=>desc ▸ subset_hull _ ⟨τ,trivial,rfl⟩) desc.le
  let c:=IsScalarTower.toAlgHom ℂ R F
  have cc:IsUnit (c d):=isUnit_iff_ne_zero.mpr (fun he=>dv ((IsFractionRing.injective R F) (he.trans (map_zero _).symm)))
  let k:L→ₐ[ℂ]F:=IsLocalization.Away.liftAlgHom d cc
  have ke(z:R):k (η z)=c z:=IsLocalization.Away.lift_eq d cc z
  have ki:Function.Injective k:=by apply (IsLocalization.lift_injective_iff _).mpr;intro h j;exact (IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors dv)).eq_iff.trans (IsFractionRing.injective R F).eq_iff.symm
  have eq:c (A a)*c (C b)*k t=1:=by
    have h:=congrArg k one;rw [map_mul,map_one,ke] at h;exact (map_mul c _ _ ▸ h)
  have nz:=mul_ne_zero_iff.mp (left_ne_zero_of_mul_eq_one eq)
  have hh i:headV (c∘v) i=c (A i):=(headV_map c.toRingHom v i).symm
  have jj i:headV (blockV B (c∘v)) i=c (C i):=by rw [show c (C i)=headV (c∘blockV B v) i from headV_map _ _ _];exact congrArg (fun z=>headV z i) (funext (fun j=>(blockV_map c.toRingHom B v j).symm))
  refine ⟨k.comp G,ki.comp gi,?_,?_⟩
  · intro i;change k (G _)=headV (c∘v) i/headV (c∘v) a;rw [vr,show u (fastSlot i)=_ from joinF ..,map_mul,map_mul,ke,ke,hh,hh];apply (eq_div_iff nz.1).mpr;linear_combination (c (A i))*eq
  · intro i;change k (G _)=headV (blockV B (c∘v)) i/headV (blockV B (c∘v)) b;rw [vr,show u (slowSlot i)=_ from joinS ..,map_mul,map_mul,ke,ke,jj,jj];apply (eq_div_iff nz.2).mpr;linear_combination (c (C i))*eq
end EAC.ResultI.Weighted15.BiProjective16
end
