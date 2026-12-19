module
public import Nodes
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Algebraic.LinearIndependent
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.SetTheory.Cardinal.Subfield

@[expose] public section
noncomputable section
open Set Filter MvPolynomial
namespace EAC.ResultI
variable {n k : ℕ} {V : Set (Point n)} {ι : Type} {K : Type} [Field K] [Algebra ℂ K]

theorem poly_eval (p : MvPolynomial ι ℂ) : Poly (fun x => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using Poly.c (ι := ι) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (Poly.x i)

theorem as_polynomial {f : (ι → ℂ) → ℂ} (hf : Poly f) :
    ∃ p : MvPolynomial ι ℂ, ∀ x, f x = eval x p := by
  induction hf with
  | c a => exact ⟨C a,by simp⟩
  | x i => exact ⟨X i,by simp⟩
  | add _ _ ih ij =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ij
    exact ⟨p+q,by simp [hp,hq]⟩
  | mul _ _ ih ij =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ij
    exact ⟨p*q,by simp [hp,hq]⟩

def Generic (V : Set (Point n)) (q : (Point n → ℂ) →ₐ[ℂ] K) :=
  (∀ f, (∀ p ∈ V, f p = 0) → q f = 0) ∧
  ∀ f, Poly f → q (fun p => f (coords p)) = 0 → ∀ p ∈ V, f (coords p) = 0

/-- A generic homomorphism on the whole ring of pointwise functions.
The ideal consists of functions zero on some nonempty basic open. -/
theorem with_generic (hi : Irred V) {P : Prop}
    (h : ∀ (L : Type) [Field L] [Algebra ℂ L] [IsAlgClosed L],
      ∀ q : (Point n → ℂ) →ₐ[ℂ] L, Generic V q → P) : P := by
  classical
  let J : Ideal (Point n → ℂ) := {
    carrier := { f | ∃ a, Poly a ∧ (∃ p ∈ V, a (coords p) ≠ 0) ∧
      ∀ p ∈ V, a (coords p) ≠ 0 → f p = 0 }
    zero_mem' := by
      obtain ⟨p,hp⟩ := hi.1
      exact ⟨_,Poly.c 1,⟨p,hp,one_ne_zero⟩,fun _ _ _ => rfl⟩
    add_mem' := by
      rintro f g ⟨a,ha,⟨p,hp,ap⟩,hf⟩ ⟨b,hb,⟨r,hr,br⟩,hg⟩
      refine ⟨_,ha.mul hb,?_,?_⟩
      · by_contra! hz
        exact (hi.2 a b ha hb hz).elim (fun he => ap (he p hp)) (fun he => br (he r hr))
      · intro x hx hne
        rw [Pi.add_apply,hf x hx (left_ne_zero_of_mul hne),hg x hx (right_ne_zero_of_mul hne),
          add_zero]
    smul_mem' := by
      rintro c f ⟨a,ha,hn,hf⟩
      exact ⟨a,ha,hn,fun p hp hne => by
        change c p * f p = 0
        rw [hf p hp hne,mul_zero]⟩ }
  have hJ : J ≠ ⊤ := by
    intro ht
    have he : (1 : Point n → ℂ) ∈ J := ht.symm ▸ Submodule.mem_top
    obtain ⟨a,_,⟨p,hp,hn⟩,hf⟩ := he
    exact one_ne_zero (α := ℂ) (hf p hp hn)
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal J hJ
  let : m.IsMaximal := hm
  let := Ideal.Quotient.field m
  let F := (Point n → ℂ) ⧸ m
  let L := AlgebraicClosure F
  let q : (Point n → ℂ) →ₐ[ℂ] L := (IsScalarTower.toAlgHom ℂ F L).comp (Ideal.Quotient.mkₐ ℂ m)
  have kill : ∀ f ∈ J, q f = 0 := by
    intro f hf
    change algebraMap F L (Ideal.Quotient.mk m f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (le hf),map_zero]
  apply h L q
  constructor
  · intro f hf
    obtain ⟨p,hp⟩ := hi.1
    exact kill f ⟨_,Poly.c 1,⟨p,hp,one_ne_zero⟩,fun p hp _ => hf p hp⟩
  · intro f hf he p hp
    by_contra hn
    let g := fun r : Point n => f (coords r)
    have hh : g*g⁻¹-1 ∈ J := by
      refine ⟨f,hf,⟨p,hp,hn⟩,fun r _ hr => ?_⟩
      change f (coords r) * (f (coords r))⁻¹ - 1 = 0
      rw [mul_inv_cancel₀ hr,sub_self]
    have hz := kill _ hh
    change q g = 0 at he
    rw [map_sub,map_mul,map_one,he,zero_mul,zero_sub,neg_eq_zero] at hz
    exact one_ne_zero hz

theorem q_eval (q : (Point n → ℂ) →ₐ[ℂ] K) (x : Point n → ι → ℂ)
    (p : MvPolynomial ι ℂ) :
    q (fun t => eval (x t) p) = aeval (fun i => q (fun t => x t i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C,aeval_C]; exact q.commutes a
  | add p r hp hr =>
    simp only [map_add]
    exact (map_add q (fun t => eval (x t) p) (fun t => eval (x t) r)).trans (by rw [hp,hr])
  | mul_X p i hp =>
    simp only [map_mul,eval_X,aeval_X]
    exact (map_mul q (fun t => eval (x t) p) (fun t => x t i)).trans (by rw [hp])

theorem indep_of_dominant {q : (Point n → ℂ) →ₐ[ℂ] K} {x : Point n → Vec k}
    (hd : Dominant V x)
    (reflects : ∀ f, Poly f → q (fun t => f (x t)) = 0 → ∀ t ∈ V, f (x t) = 0) :
    AlgebraicIndependent ℂ (fun i => q (fun t => x t i)) := by
  rw [algebraicIndependent_iff_injective_aeval]
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  rw [← q_eval q x] at hp
  apply MvPolynomial.funext
  intro y
  rw [map_zero]
  exact hd _ (poly_eval p) (reflects _ (poly_eval p) hp) y

theorem ind_coords {q : (Point n → ℂ) →ₐ[ℂ] K} (hq : Generic V q)
    {s : Fin k ↪ Coord n} (hd : Dominant V (fun p i => coords p (s i))) :
    AlgebraicIndependent ℂ (fun i => q (fun p => coords p (s i))) :=
  indep_of_dominant hd fun _ hf => hq.2 _ (hf.comp (fun a i => a (s i)) (fun _ => Poly.x _))
end EAC.ResultI
end
