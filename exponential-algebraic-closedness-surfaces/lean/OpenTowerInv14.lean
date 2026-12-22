module
public import OpenTowerExtension14
@[expose] public section
noncomputable section
open Set Function Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.OpenTower
variable {S A : Type} [CommRing A] (T : OpenTower S A)
def invEv (h : A) (x : S) (t : ℝ) : A[X]→+*ℝ := eval₂RingHom (T.ev x t) (T.v h x t)⁻¹

def clearInv (h : A) (p : A[X]) : A :=
  ∑i : Fin (p.natDegree+1),p.coeff i*h^(p.natDegree-i.val)

theorem clear_inv (h : A) (p : A[X]) (x t) (hne : T.v h x t≠0) :
    T.v (clearInv h p) x t = (T.v h x t)^p.natDegree*T.invEv h x t p := by
  unfold invEv
  rw [coe_eval₂RingHom,eval₂_eq_sum_range,←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  unfold clearInv v
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow,inv_pow]
  have le : i.val≤p.natDegree := by omega
  rw [show (T.ev x t h)^p.natDegree=(T.ev x t h)^(p.natDegree-i.val)*(T.ev x t h)^i.val by rw [←pow_add,Nat.sub_add_cancel le]]
  have e : (T.ev x t) h≠0 := hne
  field_simp

theorem invD (h : A) (good : ∀x t,t∈T.dom x→T.v h x t≠0) (p : A[X]) :
    ∃ q : A[X],∀x t,t∈T.dom x→HasDerivAt (fun u => T.invEv h x u p)
      (T.invEv h x t q / T.v T.den x t) t := by
  induction p using Polynomial.induction_on' with
  | add p q pr qr =>
    obtain ⟨p',hp⟩ := pr;obtain ⟨q',hq⟩ := qr
    refine ⟨p'+q',fun x t ht => ?_⟩
    convert! (hp x t ht).add (hq x t ht) using 1 <;> simp [add_div,Pi.add_def]
  | monomial n a =>
    refine ⟨Polynomial.monomial n (T.D a) - C a*(n:A[X])*X^(n-1)*C (T.D h)*X^2, fun x t ht => ?_⟩
    have he (u) : T.invEv h x u (Polynomial.monomial n a)=T.v a x u*(T.v h x u)⁻¹^n := by simp [invEv,v]
    simp only [he]
    convert! (T.deriv a x t ht).mul (((T.deriv h x t ht).inv (good x t ht)).pow n) using 1
    simp only [invEv,coe_eval₂RingHom,eval₂_sub,eval₂_mul,eval₂_monomial,eval₂_C,eval₂_natCast,eval₂_pow,eval₂_X,
      Pi.pow_apply,Pi.inv_apply,v]
    field_simp;ring

/-- Reciprocal of any tower member that has no zeros in any admissible fibre.
No change to the uniformity quantifiers, including for expressions downstream
of this reciprocal. -/
def invert (h : A) (good : ∀x t,t∈T.dom x→T.v h x t≠0) : OpenTower S A[X] where
  dom := T.dom
  isOpen := T.isOpen
  convex := T.convex
  ev := T.invEv h
  den := C T.den
  D p := (T.invD h good p).choose
  nonzero x t ht := by simpa only [invEv,coe_eval₂RingHom,eval₂_C] using T.nonzero x t ht
  deriv p x t ht := by simpa only [invEv,coe_eval₂RingHom,eval₂_C,v] using (T.invD h good p).choose_spec x t ht
  analytic p x := by
    intro t ht
    have eq : (fun u => T.invEv h x u p) = fun u => ∑i : Fin (p.natDegree+1),
       T.v (p.coeff i) x u*(T.v h x u)⁻¹^i.val := by
      funext u; unfold invEv v;rw [coe_eval₂RingHom,eval₂_eq_sum_range,←Fin.sum_univ_eq_sum_range]
    rw [eq];apply Finset.analyticAt_fun_sum
    intro i _;exact (T.analytic (p.coeff i) x t ht).mul (((T.analytic h x t ht).inv (good x t ht)).pow _)
  uniform p := by
    obtain ⟨K,hK⟩ := T.uniform (clearInv h p)
    have eq (x t) (ht:t∈T.dom x) : T.ev x t (clearInv h p)=0 ↔ T.invEv h x t p=0 := by
      change T.v (clearInv h p) x t=0 ↔ _
      rw [T.clear_inv h p x t (good x t ht)]
      simp [good x t ht]
    refine ⟨K,fun x ⟨t,ht,hn⟩ s hs => ?_⟩
    exact hK x ⟨t,ht,fun hh=>hn ((eq x t ht).mp hh)⟩ s (fun u hu=>⟨(hs u hu).1,(eq x u (hs u hu).1).mpr (hs u hu).2⟩)
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.OpenTower
end
