module
public import Product
public import Mathlib.RingTheory.Ideal.GoingUp
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI

theorem integral_lift {R : Type} [CommRing R] [Algebra ℂ R] (S : Type) [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hi : Function.Injective (algebraMap R S))
    (f : R →ₐ[ℂ] ℂ) :
    ∃ g : S →+* ℂ, ∀ x, g (algebraMap R S x) = f x := by
  have hsur : Function.Surjective f.toRingHom := fun x => ⟨algebraMap ℂ R x,f.commutes x⟩
  have := RingHom.ker_isMaximal_of_surjective f.toRingHom hsur
  obtain ⟨Q,hQ,he⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := S) (RingHom.ker f.toRingHom) (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]; exact bot_le)
  let E := S ⧸ Q
  let := Ideal.Quotient.field Q
  let u : S →+* E := Ideal.Quotient.mk Q
  let : Algebra ℂ E := ((u.comp (algebraMap R S)).comp (algebraMap ℂ R)).toAlgebra
  have eq : (algebraMap ℂ E).comp f.toRingHom = u.comp (algebraMap R S) := by
    apply RingHom.ext
    intro x
    change u (algebraMap R S (algebraMap ℂ R (f x))) = u (algebraMap R S x)
    rw [← sub_eq_zero,← map_sub,← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change algebraMap ℂ R (f x) - x ∈ Q.under R
    rw [he,RingHom.mem_ker]
    change f (algebraMap ℂ R (f x) - x) = 0
    rw [map_sub,f.commutes]; exact sub_self _
  have : Algebra.IsAlgebraic ℂ E := by
    constructor
    intro x
    obtain ⟨y,rfl⟩ := (show Function.Surjective u from Ideal.Quotient.mk_surjective) x
    exact (IsIntegral.map_of_comp_eq f.toRingHom u eq (Algebra.IsIntegral.isIntegral y)).isAlgebraic
  let h : E →ₐ[ℂ] ℂ := IsAlgClosed.lift
  exact ⟨h.toRingHom.comp u,fun x =>
    (congrArg h (DFunLike.congr_fun eq x).symm).trans (h.commutes (f x))⟩

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra R K]
  {S : Subalgebra R K} {g : S →+* ℂ} {x y : K} {a b : ℂ}

def AtPlace (g : S →+* ℂ) (x : K) (a : ℂ) :=
  ∃ d z : S, g d ≠ 0 ∧ x * d.val = z.val ∧ a * g d = g z

theorem AtPlace.direct (g : S →+* ℂ) (z : S) : AtPlace g z.val (g z) :=
  ⟨1,z,by simp,by simp,by simp⟩

theorem AtPlace.add (hx : AtPlace g x a) (hy : AtPlace g y b) : AtPlace g (x+y) (a+b) := by
  obtain ⟨d,u,hd,h1,h2⟩ := hx
  obtain ⟨e,v,he,h3,h4⟩ := hy
  refine ⟨d*e,u*e+v*d,by rw [map_mul]; exact mul_ne_zero hd he,?_,?_⟩
  · change (x+y)*(d.val*e.val) = u.val*e.val+v.val*d.val
    rw [← h1,← h3]
    ring
  · rw [map_add,map_mul,map_mul,map_mul,← h2,← h4]
    ring

theorem AtPlace.mul (hx : AtPlace g x a) (hy : AtPlace g y b) : AtPlace g (x*y) (a*b) := by
  obtain ⟨d,u,hd,h1,h2⟩ := hx
  obtain ⟨e,v,he,h3,h4⟩ := hy
  refine ⟨d*e,u*v,by rw [map_mul]; exact mul_ne_zero hd he,?_,?_⟩
  · change x*y*(d.val*e.val) = u.val*v.val
    rw [← h1,← h3,mul_mul_mul_comm]
  · rw [map_mul,map_mul,← h2,← h4,mul_mul_mul_comm]

theorem AtPlace.zero (h : AtPlace g x a) (hx : x = 0) : a = 0 := by
  obtain ⟨d,z,hd,h1,h2⟩ := h
  have hz : z = 0 := Subtype.ext (h1.symm.trans (by rw [hx,zero_mul];rfl))
  rw [hz,map_zero] at h2
  exact (mul_eq_zero.mp h2).resolve_right hd

variable [Algebra ℂ K] {n : ℕ}
theorem place_poly {ι : Type} (q : (Point n → ℂ) →ₐ[ℂ] K)
    (hconst : ∀ c, AtPlace g (algebraMap ℂ K c) c)
    (F : Point n → ι → ℂ) (t : ι → ℂ)
    (hp : ∀ i, AtPlace g (q (fun p => F p i)) (t i))
    {f : (ι → ℂ) → ℂ} (hf : Poly f) :
    AtPlace g (q (fun p => f (F p))) (f t) := by
  induction hf with
  | c c =>
    rw [show (fun _ : Point n => c) = algebraMap ℂ (Point n → ℂ) c from rfl, q.commutes]
    exact hconst c
  | x i => exact hp i
  | @add f h _ _ ih ij =>
    change AtPlace g (q ((fun p => f (F p)) + (fun p => h (F p)))) _
    rw [map_add]
    exact ih.add ij
  | @mul f h _ _ ih ij =>
    change AtPlace g (q ((fun p => f (F p)) * (fun p => h (F p)))) _
    rw [map_mul]
    exact ih.mul ij

omit [Algebra ℂ K] in
theorem AtPlace.cancel (hy : AtPlace g y b) (hb : b ≠ 0)
    (hxy : AtPlace g (x*y) (a*b)) : AtPlace g x a := by
  obtain ⟨d,u,hd,h1,h2⟩ := hy
  obtain ⟨e,v,_,h3,h4⟩ := hxy
  refine ⟨u*e,v*d,?_,?_,?_⟩
  · rw [map_mul,← h2]
    exact mul_ne_zero (mul_ne_zero hb hd) (by assumption)
  · change x*(u.val*e.val) = v.val*d.val
    rw [← h1,← h3]
    ring
  · rw [map_mul,map_mul,← h2,← h4]
    ring

open MvPolynomial
theorem evaluation {ι : Type} {F : Point n → ι → ℂ} {t : ι → ℂ}
    (q : (Point n → ℂ) →ₐ[ℂ] K)
    (h : ∀ f, Poly f → q (fun p => f (F p)) = 0 → f t = 0) :
    ∃ φ : Algebra.adjoin ℂ (ran q F) →ₐ[ℂ] ℂ,
      ∀ f, Poly f → ∀ z : Algebra.adjoin ℂ (ran q F), q (fun p => f (F p)) = z.val →
        φ z = f t := by
  let z := fun j => q (fun p => F p j)
  let L := Algebra.adjoin ℂ (ran q F)
  let u : ι → L := fun i => ⟨z i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  have he (P : MvPolynomial ι ℂ) : (aeval u P).val = q (fun p => eval (F p) P) :=
    (DFunLike.congr_fun (comp_aeval u L.val) P).trans (q_eval q F P).symm
  have hs : Function.Surjective (aeval (R := ℂ) u) := by
    intro w
    obtain ⟨f,hf,hf'⟩ := generated_rep (q := q) (F := F) w.property
    obtain ⟨P,hP⟩ := as_polynomial hf
    simp_rw [hP] at hf'
    exact ⟨P,Subtype.ext ((he P).trans hf')⟩
  have hk : RingHom.ker (aeval (R := ℂ) u).toRingHom ≤ RingHom.ker (aeval (R := ℂ) t).toRingHom := by
    intro P hP
    change aeval (R := ℂ) u P = 0 at hP
    change aeval (R := ℂ) t P = 0
    rw [aeval_eq_eval]
    exact h _ (poly_eval P) ((he P).symm.trans (congrArg Subtype.val hP))
  refine ⟨AlgHom.liftOfSurjective (aeval (R := ℂ) u) hs (aeval (R := ℂ) t) hk,?_⟩
  intro f hf w hw
  obtain ⟨P,hP⟩ := as_polynomial hf
  simp_rw [hP] at hw ⊢
  have e : w = aeval (R := ℂ) u P := Subtype.ext (hw.symm.trans (he P).symm)
  rw [e,AlgHom.liftOfSurjective_apply,aeval_eq_eval]
end EAC.ResultI
end
