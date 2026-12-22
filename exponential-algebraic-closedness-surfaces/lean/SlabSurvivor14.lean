module
public import Frontier12
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Path.Relative.Slab

variable {K R ι : Type*} [Field K] [CommRing R] [Algebra K R]

/-- Dividing by a repeated factor loses at most one power under a logarithmic
    derivation, including after subtraction of its eigenvalue times the identity. -/
theorem drop_power (δ : Derivation K R R) (c : K) (p x : R) (n : ℕ)
    (h : p ^ (n+1) ∣ x) : p ^ n ∣ δ x - c • x := by
  obtain ⟨y,rfl⟩ := h
  use p * δ y + (n+1 : ℕ) • (y * δ p) - algebraMap K R c * p * y
  rw [δ.leibniz,δ.leibniz_pow,pow_succ]
  simp only [Nat.add_one_sub_one,smul_eq_mul,Algebra.smul_def]
  ring

/-- A sum of N unit eigenvectors with pairwise distinct eigenvalues cannot have
    multiplicity N at any nonunit. This is the algebraic sparse multiplicity
    estimate in the slab test, with no genericity assumption on the coefficients. -/
theorem sparse_multiplicity {p : R} (hp : ¬ IsUnit p) (δ : Derivation K R R)
    (s : Finset ι) (lam : ι → K) (v : ι → R)
    (hs : s.Nonempty) (hl : Set.InjOn lam (↑s : Set ι))
    (hu : ∀ i ∈ s, IsUnit (v i)) (he : ∀ i ∈ s, δ (v i) = lam i • v i) :
    ¬ p ^ s.card ∣ ∑ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => simp at hs
  | @insert a s ha ih =>
    intro h
    rw [Finset.card_insert_of_notMem ha,Finset.sum_insert ha] at h
    rcases s.eq_empty_or_nonempty with rfl|hs'
    · simp only [Finset.card_empty,zero_add,pow_one,Finset.sum_empty,add_zero] at h
      exact hp (isUnit_of_dvd_unit h (hu a (Finset.mem_insert_self ..)))
    let w := fun i => (lam i - lam a) • v i
    have hw i (hi : i ∈ s) : IsUnit (w i) := by
      have hn : lam i ≠ lam a := fun H => ha ((hl (Finset.mem_insert_of_mem hi)
        (Finset.mem_insert_self ..) H) ▸ hi)
      rw [show w i = algebraMap K R (lam i - lam a) * v i from Algebra.smul_def ..]
      exact ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map (algebraMap K R)).mul
        (hu i (Finset.mem_insert_of_mem hi))
    have H := drop_power δ (lam a) p _ s.card h
    have eq : δ (v a + ∑ i ∈ s, v i) - lam a • (v a + ∑ i ∈ s, v i) =
        ∑ i ∈ s, w i := by
      rw [map_add,map_sum,he a (Finset.mem_insert_self ..),smul_add,
        add_sub_add_left_eq_sub,Finset.smul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i hi => by
        rw [he i (Finset.mem_insert_of_mem hi)]
        exact (sub_smul ..).symm
    rw [eq] at H
    apply (ih w hs' (fun _ hi _ hj => hl (Finset.mem_insert_of_mem hi)
      (Finset.mem_insert_of_mem hj)) hw) _ H
    intro i hi
    simp only [w,Derivation.map_smul,he i (Finset.mem_insert_of_mem hi)]
    rw [smul_comm]

variable [IsDomain R] [UniqueFactorizationMonoid R]

/-- A genuine irreducible factor surviving the avoidance equation, whenever
    the sparse polynomial cannot divide the relevant power of that equation. -/
theorem surviving_factor {F B : R} (hf : F ≠ 0) (n : ℕ)
    (mult : ∀ G : R, Irreducible G → G ∣ F → ¬ G^(n+1) ∣ F)
    (sep : ¬F ∣ B^n) : ∃ G : R, Irreducible G ∧ G ∣ F ∧ ¬ G ∣ B := by
  classical
  by_contra! h
  apply sep
  apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hf).mpr
  intro G hG
  by_cases hGF : G ∣ F
  · have hn := (emultiplicity_lt_iff_not_dvd).mpr (mult G hG.irreducible hGF)
    have hle : emultiplicity G F ≤ n := by
      simpa using (Order.le_of_lt_add_one (by simpa only [Nat.cast_add,Nat.cast_one] using hn))
    exact hle.trans (pow_dvd_iff_le_emultiplicity.mp (pow_dvd_pow_of_dvd
      (h G hG.irreducible hGF) n))
  rw [emultiplicity_eq_zero.mpr hGF]
  exact bot_le


open AddMonoidAlgebra

section Laurent
variable {A : Type*} [AddCommGroup A]

/-- The actual Euler derivation on a split torus's group algebra, including
    negative exponents. Its eigenvalue on a monomial is the chosen character weight. -/
def eulerLinear (wt : A →+ K) : AddMonoidAlgebra K A →ₗ[K] AddMonoidAlgebra K A :=
  (Finsupp.linearCombination K (fun a => single a (wt a))).comp (coeffLinearEquiv K).toLinearMap

theorem euler_single (wt : A →+ K) (a : A) (c : K) :
    eulerLinear wt (single a c) = single a (wt a * c) := by
  change Finsupp.linearCombination K _ (Finsupp.single a c) = _
  rw [Finsupp.linearCombination_single,AddMonoidAlgebra.smul_single,smul_eq_mul,mul_comm]

def euler (wt : A →+ K) : Derivation K (AddMonoidAlgebra K A) (AddMonoidAlgebra K A) := by
  apply Derivation.mk' (eulerLinear wt)
  intro x y
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [add_mul,map_add,add_smul,smul_add,ha,hb]; abel
  | single a c =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [mul_add,map_add,add_smul,smul_add,ha,hb]; abel
    | single b d =>
      simp only [smul_eq_mul,single_mul_single,euler_single,map_add,add_comm b a,
        ← single_add]
      congr 1
      ring

theorem euler_single_smul (wt : A →+ K) (a : A) (c : K) :
    euler wt (single a c) = wt a • single a c := by
  change eulerLinear wt _ = _
  rw [euler_single,smul_single,smul_eq_mul]

theorem unit_single' (a : A) {c : K} (hc : c ≠ 0) : IsUnit (single a c : AddMonoidAlgebra K A) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨single (-a) c⁻¹,?_⟩
  rw [single_mul_single,add_neg_cancel,mul_inv_cancel₀ hc]
  rfl

theorem laurent_multiplicity_weight (wt : A →+ K) (F G : AddMonoidAlgebra K A)
    (hf : F ≠ 0) (hg : ¬ IsUnit G)
    (hw : Set.InjOn wt (↑F.coeff.support : Set A)) :
    ¬ G ^ F.coeff.support.card ∣ F := by
  classical
  have H := sparse_multiplicity hg (euler wt) F.coeff.support wt
    (fun i => single i (F.coeff i)) ?_ hw
    (fun i hi => unit_single' _ (Finsupp.mem_support_iff.mp hi))
    (fun i _ => euler_single_smul ..)
  · change ¬G ^ F.coeff.support.card ∣ F.coeff.sum single at H
    rwa [sum_coeff_single] at H
  apply Finset.nonempty_iff_ne_empty.mpr
  intro e
  apply hf
  have := Finsupp.support_eq_empty.mp e
  exact AddMonoidAlgebra.coeff_injective (by simpa using this)
end Laurent

section IntegerWeights
variable [CharZero K] {r : ℕ}

def weightCode (a : Fin r → ℤ) : Polynomial K :=
  ∑ i, Polynomial.monomial i.val (a i : K)

omit [CharZero K] in
theorem weightCode_coeff (a : Fin r → ℤ) (i : Fin r) :
    (weightCode (K := K) a).coeff i.val = (a i : K) := by
  classical
  simp [weightCode,Polynomial.coeff_monomial,Fin.val_inj]

theorem weightCode_injective : Function.Injective (weightCode (K := K) (r := r)) := by
  intro a b eq
  funext i
  have h := congrArg (fun p : Polynomial K => p.coeff i.val) eq
  rw [weightCode_coeff,weightCode_coeff] at h
  exact_mod_cast h

def intWeight (z : K) : (Fin r → ℤ) →+ K where
  toFun a := ∑ i, (a i : K) * z ^ i.val
  map_zero' := by simp
  map_add' a b := by simp [Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]

omit [CharZero K] in
theorem intWeight_eval (z : K) (a : Fin r → ℤ) :
    intWeight z a = (weightCode a).eval z := by
  simp [intWeight,weightCode,Polynomial.eval_finsetSum,Polynomial.eval_monomial]

/-- A single integral-exponent separating direction exists over every
    characteristic-zero specialization field. Only the finite support is separated. -/
theorem exists_weight (s : Finset (Fin r → ℤ)) :
    ∃ wt : (Fin r → ℤ) →+ K, Set.InjOn wt (↑s : Set (Fin r → ℤ)) := by
  classical
  let E := s.biUnion fun a => s.biUnion fun b =>
    ((weightCode (K := K) a - weightCode b).roots.toFinset)
  obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset E
  refine ⟨intWeight z,?_⟩
  intro a ha b hb eq
  by_contra hn
  apply hz
  have hne : weightCode (K := K) a - weightCode b ≠ 0 :=
    sub_ne_zero.mpr (weightCode_injective.ne hn)
  refine Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_biUnion.mpr ⟨b,hb,?_⟩⟩
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hne,Polynomial.IsRoot,Polynomial.eval_sub,
    ← intWeight_eval,← intWeight_eval,eq,sub_self]

theorem laurent_multiplicity (F G : AddMonoidAlgebra K (Fin r → ℤ))
    (hf : F ≠ 0) (hg : ¬IsUnit G) : ¬G ^ F.coeff.support.card ∣ F := by
  obtain ⟨wt,hw⟩ := exists_weight (K := K) F.coeff.support
  exact laurent_multiplicity_weight wt F G hf hg hw

end IntegerWeights


section Width
variable {A : Type*} [AddCommGroup A]
open scoped Pointwise

/-- The support maximum in any real direction; zero is given the harmless value 0. -/
def topWeight (wt : A →+ ℝ) (F : AddMonoidAlgebra K A) : ℝ := by
  classical
  exact if h : F.coeff.support.Nonempty then F.coeff.support.sup' h wt else 0

theorem support_ne {F : AddMonoidAlgebra K A} (hf : F ≠ 0) : F.coeff.support.Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro h
  exact hf (coeff_injective (by simpa using Finsupp.support_eq_empty.mp h))

theorem le_topWeight (wt : A →+ ℝ) {F : AddMonoidAlgebra K A} {a : A}
    (ha : a ∈ F.coeff.support) : wt a ≤ topWeight wt F := by
  classical
  rw [topWeight,dite_eq_left (show F.coeff.support.Nonempty from ⟨a,ha⟩)]
  exact Finset.le_sup' _ ha

theorem attain_topWeight (wt : A →+ ℝ) {F : AddMonoidAlgebra K A} (hf : F ≠ 0) :
    ∃ a ∈ F.coeff.support, wt a = topWeight wt F := by
  classical
  obtain ⟨a,ha,e⟩ := Finset.exists_mem_eq_sup' (support_ne hf) wt
  exact ⟨a,ha,by rw [topWeight,dite_eq_left (support_ne hf),e]⟩

variable [UniqueSums A]

/-- The top face does not disappear under multiplication. Ties in the weight
    are permitted: select a uniquely representable sum *inside the top faces*,
    whereupon weight maximality makes it unique among the full supports. -/
theorem topWeight_mul (wt : A →+ ℝ) {F G : AddMonoidAlgebra K A} (hf : F ≠ 0) (hg : G ≠ 0) :
    topWeight wt (F*G) = topWeight wt F + topWeight wt G := by
  classical
  obtain ⟨m,hm,he⟩ := attain_topWeight wt (mul_ne_zero hf hg)
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset F G hm)
  apply le_antisymm
  · rw [← he,map_add]
    exact add_le_add (le_topWeight wt ha) (le_topWeight wt hb)
  let P := F.coeff.support.filter fun t => wt t = topWeight wt F
  let Q := G.coeff.support.filter fun t => wt t = topWeight wt G
  have hp : P.Nonempty := Finset.filter_nonempty_iff.mpr (attain_topWeight wt hf)
  have hq : Q.Nonempty := Finset.filter_nonempty_iff.mpr (attain_topWeight wt hg)
  obtain ⟨a,ha,b,hb,hu⟩ := UniqueSums.uniqueAdd_of_nonempty hp hq
  obtain ⟨ha,ea⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,eb⟩ := Finset.mem_filter.mp hb
  have uniq : UniqueAdd F.coeff.support G.coeff.support a b := by
    intro i j hi hj eq
    have eq' := congrArg wt eq
    simp only [map_add,ea,eb] at eq'
    have h1 := le_topWeight wt hi
    have h2 := le_topWeight wt hj
    exact hu (Finset.mem_filter.mpr ⟨hi,by linarith⟩)
      (Finset.mem_filter.mpr ⟨hj,by linarith⟩) eq
  have hterm : a+b ∈ (F*G).coeff.support := Finsupp.mem_support_iff.mpr
    ((coeff_mul_add_of_uniqueAdd uniq).trans_ne
      (mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)))
  rw [← ea,← eb,← map_add]
  exact le_topWeight wt hterm

def directionalWidth (wt : A →+ ℝ) (F : AddMonoidAlgebra K A) : ℝ :=
  topWeight wt F + topWeight (-wt) F

omit [UniqueSums A] in
theorem width_nonneg (wt : A →+ ℝ) {F : AddMonoidAlgebra K A} (hf : F ≠ 0) :
    0 ≤ directionalWidth wt F := by
  obtain ⟨a,ha⟩ := support_ne hf
  have hi := le_topWeight wt ha
  have lo := le_topWeight (-wt) ha
  change -wt a ≤ _ at lo
  unfold directionalWidth
  linarith

theorem width_mul (wt : A →+ ℝ) {F G : AddMonoidAlgebra K A} (hf : F ≠ 0) (hg : G ≠ 0) :
    directionalWidth wt (F*G) = directionalWidth wt F + directionalWidth wt G := by
  simp only [directionalWidth,topWeight_mul _ hf hg]
  abel

theorem width_one (wt : A →+ ℝ) : directionalWidth wt (1 : AddMonoidAlgebra K A) = 0 := by
  have he := width_mul wt (F := (1 : AddMonoidAlgebra K A)) (G := 1) one_ne_zero one_ne_zero
  rw [one_mul] at he
  linarith

theorem width_pow (wt : A →+ ℝ) {F : AddMonoidAlgebra K A} (hf : F ≠ 0) (n : ℕ) :
    directionalWidth wt (F ^ n) = n * directionalWidth wt F := by
  induction n with
  | zero => simp [width_one]
  | succ n ih =>
    rw [pow_succ,width_mul wt (pow_ne_zero n hf) hf,ih,Nat.cast_succ]
    ring

theorem not_dvd_pow_of_width (wt : A →+ ℝ) {F B : AddMonoidAlgebra K A}
    (hf : F ≠ 0) (hb : B ≠ 0) (n : ℕ)
    (hsep : n * directionalWidth wt B < directionalWidth wt F) : ¬F ∣ B^n := by
  rintro ⟨Q,he⟩
  have hQ : Q ≠ 0 := fun h => (pow_ne_zero n hb) (he.trans (by rw [h,mul_zero]))
  have ew := congrArg (directionalWidth wt) he
  rw [width_pow wt hb,width_mul wt hf hQ] at ew
  have hz := width_nonneg wt hQ
  linarith

end Width


section Factorization
variable {r : ℕ}
abbrev LaurentRing (K : Type*) [Field K] (r : ℕ) := AddMonoidAlgebra K (Fin r → ℤ)

def exps : (Fin r →₀ ℕ) →+ (Fin r → ℤ) where
  toFun a i := (a i : ℤ)
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem exps_injective : Function.Injective (exps (r := r)) := by
  intro a b e
  ext i
  exact Int.ofNat_inj.mp (congrFun e i)

def polynomialIncl : MvPolynomial (Fin r) K →+* LaurentRing K r := mapDomainRingHom K exps

theorem incl_single (a : Fin r →₀ ℕ) (c : K) :
    polynomialIncl (single a c) = single (exps a) c := mapDomain_single ..

/-- Clear all negative exponents at once by one invertible monomial. -/
theorem laurent_fraction (F : LaurentRing K r) :
    ∃ a b : MvPolynomial (Fin r) K,
      IsUnit (polynomialIncl b) ∧ F * polynomialIncl b = polynomialIncl a := by
  classical
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0,1,by simp,by simp⟩
  | add X Y hx hy =>
    obtain ⟨a,b,hb,ex⟩ := hx
    obtain ⟨c,d,hd,ey⟩ := hy
    refine ⟨a*d+c*b,b*d,by rw [map_mul]; exact hb.mul hd,?_⟩
    simp only [map_mul,map_add,add_mul]
    calc
      X * (polynomialIncl b * polynomialIncl d) +
          Y * (polynomialIncl b * polynomialIncl d) =
        X * polynomialIncl b * polynomialIncl d +
          Y * polynomialIncl d * polynomialIncl b := by ring
      _ = _ := by rw [ex,ey]
  | single t c =>
    let pos : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (t i).toNat
    let neg : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (-t i).toNat
    refine ⟨single pos c,single neg 1,?_,?_⟩
    · rw [incl_single]
      exact unit_single' _ one_ne_zero
    rw [incl_single,incl_single,single_mul_single,mul_one]
    congr 1
    funext i
    change t i + ↑(-t i).toNat = ↑(t i).toNat
    omega

/-- Split Laurent polynomials over an arbitrary field are a UFD. The typeclass
    is derived from the polynomial ring via its actual monomial localization. -/
theorem laurent_ufd : UniqueFactorizationMonoid (LaurentRing K r) := by
  classical
  let inc := polynomialIncl (K := K) (r := r)
  let _ : Algebra (MvPolynomial (Fin r) K) (LaurentRing K r) := inc.toAlgebra
  let T : Submonoid (MvPolynomial (Fin r) K) :=
    {carrier := {b | IsUnit (inc b)},one_mem' := by simp,
     mul_mem' := fun ha hb => by simpa only [Set.mem_ofPred_eq,map_mul] using ha.mul hb}
  have _ : IsLocalization T (LaurentRing K r) := by
    apply (isLocalization_iff T (LaurentRing K r)).mpr
    refine ⟨fun y => y.property,?_,?_⟩
    · intro z
      obtain ⟨a,b,hb,eq⟩ := laurent_fraction z
      exact ⟨⟨a,⟨b,hb⟩⟩,eq⟩
    · intro a b hab
      have e : a = b := mapDomain_injective (R := K) exps_injective hab
      exact ⟨1,by rw [e]⟩
  exact UniqueFactorizationMonoid.of_isLocalization T (LaurentRing K r)

/-- Sharp divisor survival in the actual Laurent ring, not an abstract UFD
    assumption: a narrower avoidance equation cannot contain every factor.
    Tied weights of arbitrary multiplicity on the support are allowed. -/
theorem slab_factor [CharZero K] (wt : (Fin r → ℤ) →+ ℝ) {F B : LaurentRing K r}
    (hf : F ≠ 0) (hb : B ≠ 0)
    (hwidth : (F.coeff.support.card - 1 : ℕ) * directionalWidth wt B < directionalWidth wt F) :
    ∃ G : LaurentRing K r, Irreducible G ∧ G ∣ F ∧ ¬ G ∣ B := by
  let _ : UniqueFactorizationMonoid (LaurentRing K r) := laurent_ufd
  have hN := Finset.card_pos.mpr (support_ne hf)
  apply surviving_factor hf (F.coeff.support.card - 1) ?_ (not_dvd_pow_of_width wt hf hb _ hwidth)
  intro G hG _
  rw [Nat.sub_add_cancel hN]
  exact laurent_multiplicity F G hf hG.not_isUnit
end Factorization

end EAC.ResultI.Count.HP.Path.Relative.Slab
end
