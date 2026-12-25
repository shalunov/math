import PID.BoundedBaer
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Splitting the longest cyclic summands in a primary bounded module. -/

noncomputable section

namespace PIDVariant

universe u
variable {R M : Type u} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
variable {p : R}

/-- A map out of a free module over R/(p^(e+1)) which detects zero on
multiples of p^e is injective. First check the kernel on the p-socle,
then descend on the power killing a kernel element. -/
theorem injective_from_top_layer {ι : Type u} (hp : p ≠ 0) (e : ℕ)
    {N : Type u} [AddCommGroup N] [Module (R ⧸ Ideal.span {p ^ (e+1)}) N]
    (f : (ι →₀ R ⧸ Ideal.span {p ^ (e+1)}) →ₗ[R ⧸ Ideal.span {p ^ (e+1)}] N)
    (ht : ∀ x, Ideal.Quotient.mk (Ideal.span {p ^ (e+1)}) (p ^ e) • f x = 0 →
      Ideal.Quotient.mk (Ideal.span {p ^ (e+1)}) (p ^ e) • x = 0) :
    Function.Injective f := by
  let q := Ideal.Quotient.mk (Ideal.span {p ^ (e+1)})
  have h : ∀ (n : ℕ) x, f x = 0 → q (p ^ n) • x = 0 → x = 0 := by
    intro n
    induction n with
    | zero =>
      intro x _ hx
      simpa only [pow_zero, map_one, one_smul] using hx
    | succ n ih =>
      intro x hx hz
      have hp' : q p • x = 0 := by
        apply ih
        · rw [map_smul, hx, smul_zero]
        · rw [smul_smul, ← map_mul, ← pow_succ]
          exact hz
      obtain ⟨y, rfl⟩ := quotient_finsupp_factor (pow_ne_zero (e+1) hp) (pow_succ p e) x hp'
      apply ht
      rwa [← map_smul]
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply h (e+1) x hx
  rw [show q (p ^ (e+1)) = 0 from Ideal.Quotient.mk_singleton_self _, zero_smul]

variable [IsPrincipalIdealRing R]

set_option maxHeartbeats 800000 in
/-- Take the basis of the image of multiplication by p^e, over the residue
field, and lift to M. The resulting free module over R/(p^(e+1)) embeds,
and the quotient has exponent at most p^e. The map admits a retraction. -/
theorem split_longest_layer (hp : Irreducible p) (e : ℕ)
    (hM : Module.IsTorsionBy R M (p ^ (e+1))) :
    ∃ (ι : Type u) (j : (ι →₀ R ⧸ Ideal.span {p ^ (e+1)}) →ₗ[R] M)
        (s : M →ₗ[R] (ι →₀ R ⧸ Ideal.span {p ^ (e+1)})),
      s.comp j = LinearMap.id ∧ Module.IsTorsionBy R (M ⧸ LinearMap.range j) (p ^ e) := by
  classical
  let A := R ⧸ Ideal.span {p ^ (e+1)}
  let q := Ideal.Quotient.mk (Ideal.span {p ^ (e+1)})
  let k := R ⧸ Ideal.span {p}
  have := PrincipalIdealRing.isMaximal_of_irreducible hp
  let : Field k := Ideal.Quotient.field _
  let : Module A M := hM.module
  let m : M →ₗ[R] M := p ^ e • LinearMap.id
  let T := LinearMap.range m
  let t : M →ₗ[R] T := m.rangeRestrict
  have hT : Module.IsTorsionBy R T p := by
    rintro ⟨x, y, rfl⟩
    apply Subtype.ext
    change p • (p ^ e • y) = 0
    rw [← mul_smul, ← pow_succ']
    exact @hM y
  let : Module k T := hT.module
  let ι := Module.Free.ChooseBasisIndex k T
  let b : Module.Basis ι k T := Module.Free.chooseBasis k T
  choose v hv using fun i => m.surjective_rangeRestrict (b i)
  let j : (ι →₀ A) →ₗ[A] M := Finsupp.linearCombination A v
  have hj : ∀ i (r : R), j (Finsupp.single i (q r)) = r • v i := by
    intro i r
    unfold j
    rw [Finsupp.linearCombination_single]
    rfl
  -- Send a residue-field coefficient r to p^e r in A.
  have hz : (LinearMap.toSpanSingleton R A (q (p ^ e))) p = 0 := by
    change q p * q (p ^ e) = 0
    rw [← map_mul, ← pow_succ']
    exact Ideal.Quotient.mk_singleton_self _
  let c : k →ₗ[R] A := Submodule.liftQSpanSingleton p _ hz
  let C : (ι →₀ k) →ₗ[R] (ι →₀ A) := Finsupp.mapRange.linearMap c
  have hc (i : ι) : C (Finsupp.single i 1) = Finsupp.single i (q (p ^ e)) := by
    change Finsupp.mapRange c (map_zero c) (Finsupp.single i 1) = _
    rw [Finsupp.mapRange_single]
    have h1 : c 1 = q (p ^ e) := by
      change (1 : R) • q (p ^ e) = _
      rw [one_smul]
    rw [h1]
  have hcoord (x : ι →₀ A) : C (b.repr (t (j x))) = q (p ^ e) • x := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂, smul_add]
    | single i a =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [hj, map_smul, show t (v i) = b i from hv i]
      change C (b.repr (Ideal.Quotient.mk (Ideal.span {p}) r • b i)) = _
      rw [map_smul, b.repr_self]
      change C (r • Finsupp.single i 1) = _
      rw [map_smul, hc, Finsupp.smul_single, Finsupp.smul_single]
      exact congrArg (Finsupp.single i) (mul_comm (q r) (q (p ^ e)))
  have hinj : Function.Injective j := by
    apply injective_from_top_layer hp.ne_zero e
    intro x hx
    have ht : t (j x) = 0 := Subtype.ext hx
    rw [← hcoord, ht, map_zero, map_zero]
  obtain ⟨s, hs⟩ := (quotient_finsupp_baer ι (pow_ne_zero (e+1) hp.ne_zero)).extension_property
    j hinj LinearMap.id
  let jR := j.restrictScalars R
  refine ⟨ι, jR, s.restrictScalars R, LinearMap.ext (fun x => DFunLike.congr_fun hs x), ?_⟩
  rw [Module.isTorsionBy_quotient_iff]
  have hr : ∀ y : T, (y : M) ∈ LinearMap.range jR := by
    intro y
    have hy : y ∈ Submodule.span k (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine ⟨Finsupp.single i (q (p ^ e)), ?_⟩
      exact (hj i _).trans (congrArg Subtype.val (hv i))
    | zero => exact (LinearMap.range jR).zero_mem
    | add x y _ _ hx hy => exact (LinearMap.range jR).add_mem hx hy
    | smul a x _ hx =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact (LinearMap.range jR).smul_mem r hx
  exact fun x => hr (t x)

end PIDVariant
