module
public import SlabHypersurface14

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative.Slab
variable {K A : Type*} [Field K] [AddCommGroup A]

def charProjection (a : A) (l : A →+ ℤ) : A →+ A where
  toFun v := v-l v • a
  map_zero' := by simp
  map_add' x y := by simp only [map_add,add_zsmul]; abel

def charTwist (l : A →+ ℤ) (c : Kˣ) : Multiplicative A →* Kˣ where
  toFun v := c^(l v.toAdd)
  map_one' := by simp
  map_mul' v u := by simp [zpow_add]

def characterUnit {S : Type*} [CommRing S] [Algebra K S] (q : K[A] →ₐ[K] S) :
    Multiplicative A →* Sˣ := (q.toMonoidHom.comp (AddMonoidAlgebra.of K A)).toHomUnits

theorem characterUnit_val {S : Type*} [CommRing S] [Algebra K S] (q : K[A] →ₐ[K] S) (v : A) :
    (characterUnit q (.ofAdd v) : S) = q (single v 1) := rfl

theorem binomial_agreement {S : Type*} [CommRing S] [Algebra K S]
    (q : K[A] →ₐ[K] S) (a : A) (l : A →+ ℤ) (c : Kˣ)
    (ha : q (single a 1) = algebraMap K S (c:K)) (F : K[A]) :
    q F = q (coset (charProjection a l) (charTwist l c) F) := by
  classical
  let U := characterUnit q
  let e := Units.map (algebraMap K S).toMonoidHom
  have Ua : U (.ofAdd a) = e c := Units.ext ha
  have decomp (v : A) : U (.ofAdd v) = e (c^(l v)) * U (.ofAdd (charProjection a l v)) := by
    rw [map_zpow,← Ua,← map_zpow,← map_mul]
    apply congrArg U
    apply Multiplicative.toAdd.injective
    change v = l v • a + (v-l v • a)
    abel
  have mon (v : A) : q (single v 1) = algebraMap K S ((c^(l v):Kˣ):K) *
      q (single (charProjection a l v) 1) := congrArg Units.val (decomp v)
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p g hp hg => rw [map_add,map_add,map_add,hp,hg]
  | single v t =>
    rw [coset_single]
    have single_smul (a : A) (k : K) : (single a k : K[A]) = k • single a (1:K) := by simp
    rw [single_smul v t,single_smul _ (t * _),map_smul,map_smul,mon,Algebra.smul_def,Algebra.smul_def]
    change _ = algebraMap K S (t*((c^(l v):Kˣ):K)) * _
    rw [map_mul,mul_assoc]

/-- A primitive Laurent binomial is prime: on the quotient the full coordinate
    algebra retracts to the kernel-lattice algebra by the actual character twist. -/
theorem primitive_binomial_prime [IsDomain K[A]] (a : A) (l : A →+ ℤ) (hl : l a = 1)
    (c : Kˣ) : Prime (single a (1:K) - single 0 (c:K) : K[A]) := by
  classical
  let b : K[A] := single a 1 - single 0 (c:K)
  let φ := coset (charProjection a l) (charTwist l c)
  have hzero : φ b = 0 := by
    simp [φ,b,coset_single,charProjection,charTwist,hl]
  let I := Ideal.span ({b} : Set K[A])
  let q := Ideal.Quotient.mkₐ K I
  have hq : q (single a 1) = algebraMap K (K[A] ⧸ I) (c:K) :=
    sub_eq_zero.mp (show q (single a 1) - q (single 0 (c:K)) = 0 from
      (map_sub q _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.mem_span_singleton_self b))
  have eq : I = RingHom.ker φ.toRingHom := by
    refine le_antisymm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzero)) ?_
    intro x hx
    change φ x = 0 at hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q x = 0
    rw [binomial_agreement q a l c hq]
    exact (congrArg q hx).trans (map_zero q)
  have ha : a ≠ 0 := fun h => by simp [h] at hl
  have hb : b ≠ 0 := by
    intro h
    have he := congrArg (fun x : K[A] => x.coeff a) h
    simp [b,coeff_single,Ne.symm ha] at he
  apply (Ideal.span_singleton_prime hb).mp
  change I.IsPrime
  rw [eq]
  exact RingHom.ker_isPrime _

/-- Every nonzero integral row has a primitive direction, equipped with the
    explicit retracting integer functional. -/
theorem primitive_part {n : ℕ} (a : Fin n → ℤ) (ha : a ≠ 0) :
    ∃ (m : ℕ) (v : Fin n → ℤ) (l : (Fin n → ℤ) →+ ℤ),
      0 < m ∧ a = m • v ∧ l v = 1 := by
  classical
  let L : (Fin n → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun b => ∑ i, b i * a i
      map_add' := fun b c => by simp [add_mul,Finset.sum_add_distrib]
      map_smul' := fun b c => by simp [Finset.mul_sum,mul_assoc] }
  let I : Ideal ℤ := LinearMap.range L
  let t := Submodule.IsPrincipal.generator I
  have hi (i : Fin n) : a i ∈ I := by
    refine ⟨standardUnit i,?_⟩
    simp [L,standardUnit,Pi.single_apply]
  have ht : t ≠ 0 := by
    intro h
    have hb : I = ⊥ := (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).mpr h
    apply ha
    ext i
    have hv := hi i
    simpa [hb] using hv
  let m := t.natAbs
  have ti : (m:ℤ) ∈ I := by
    have h := Submodule.IsPrincipal.generator_mem I
    change t ∈ I at h
    rw [Int.natCast_natAbs,abs_eq_max_neg]
    rcases le_total (-t) t with ht|ht
    · simpa [max_eq_left ht] using h
    simpa [max_eq_right ht] using I.neg_mem h
  obtain ⟨w,hw⟩ := ti
  change ∑ i, w i * a i = (m:ℤ) at hw
  have dv (i : Fin n) : (m:ℤ) ∣ a i := by
    rw [Int.natCast_natAbs,abs_dvd]
    exact (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (hi i)
  choose v hv using dv
  let l : (Fin n → ℤ) →+ ℤ :=
    { toFun := fun x => ∑ i, w i*x i
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add,Finset.sum_add_distrib] }
  have hm : m ≠ 0 := Int.natAbs_ne_zero.mpr ht
  refine ⟨m,v,l,Nat.pos_of_ne_zero hm,funext (fun i => ?_),?_⟩
  · simpa [Pi.smul_apply,nsmul_eq_mul] using hv i
  · have eq : (m:ℤ)*l v = m := by
      calc
        (m:ℤ)*l v = ∑ i, (m:ℤ)*(w i*v i) := by dsimp [l]; rw [Finset.mul_sum]
        _ = ∑ i, w i*a i := Finset.sum_congr rfl (fun i _ => by rw [hv i]; ring)
        _ = m := hw
    exact mul_left_cancel₀ (by exact_mod_cast hm : (m:ℤ) ≠ 0) (eq.trans (mul_one _).symm)

/-- Over an algebraically closed constant field every algebraic element in a
    domain lies in the image of that constant field, with no closure hypothesis
    on the ambient function field. -/
theorem algebraic_constant {k S : Type*} [Field k] [IsAlgClosed k] [CommRing S] [IsDomain S]
    [Algebra k S] {x : S} (hx : IsAlgebraic k x) : ∃ t : k, algebraMap k S t = x := by
  have hi := hx.isIntegral
  have hs := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  have h := minpoly.aeval k x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one hs,minpoly.monic hi,Polynomial.C_1,one_mul,
    map_add,Polynomial.aeval_X,Polynomial.aeval_C,add_eq_zero_iff_eq_neg] at h
  exact ⟨_,(map_neg _ _).trans h.symm⟩

/-- The non-binomial conclusion really implies multiplicative freeness over
    the algebraically closed CONSTANT field, not necessarily over the generic
    curve field. Nonprimitive characters are handled by extracting their integer
    content, descending algebraic constants, and testing the primitive factor. -/
theorem no_constant_character {k L : Type*} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    {n : ℕ} (G : LaurentRing L n) (hG : Irreducible G)
    (nonbin : ∀ (v : Fin n → ℤ) (t : L), ¬ Associated G (single v 1 - single 0 t))
    {a : Fin n → ℤ} (ha : a ≠ 0) (t : k) :
    ¬ G ∣ (single a 1 - single 0 (algebraMap k L t) : LaurentRing L n) := by
  classical
  let _ : UniqueFactorizationMonoid (LaurentRing L n) := laurent_ufd
  let I := Ideal.span ({G} : Set (LaurentRing L n))
  have hI : I.IsPrime := (Ideal.span_singleton_prime hG.ne_zero).mpr hG.prime
  let Q := LaurentRing L n ⧸ I
  let q : LaurentRing L n →ₐ[L] Q := Ideal.Quotient.mkₐ L I
  let φ := (algebraMap L Q).comp (algebraMap k L)
  let _ : Algebra k Q := φ.toAlgebra
  let U := characterUnit q
  obtain ⟨m,v,l,hm,hav,hl⟩ := primitive_part a ha
  intro h
  have e₀ : q (single a 1) = algebraMap k Q t :=
    sub_eq_zero.mp ((map_sub q _ _).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)))
  let u : Q := U (.ofAdd v)
  have he : u^m = algebraMap k Q t := by
    have eu : (U (.ofAdd v))^m = U (.ofAdd a) := by
      rw [← map_pow,hav]; rfl
    exact (congrArg Units.val eu).trans e₀
  have hu : IsAlgebraic k u :=
    IsAlgebraic.of_pow hm (he ▸ isAlgebraic_algebraMap t)
  obtain ⟨z,hz⟩ := algebraic_constant hu
  have hzne : z ≠ 0 := by
    intro hz0
    have hne : u ≠ 0 := Units.ne_zero _
    exact hne (hz.symm.trans (by rw [hz0,map_zero]))
  let c : Lˣ := Units.mk0 (algebraMap k L z) (by simpa using (algebraMap k L).injective.ne hzne)
  let B : LaurentRing L n := single v 1 - single 0 (c:L)
  have div : G ∣ B := by
    have eq : q B = 0 := by
      dsimp only [B]
      rw [map_sub,sub_eq_zero]
      exact hz.symm
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp eq)
  exact nonbin v (c:L) (hG.associated_of_dvd (primitive_binomial_prime v l hl c).irreducible div)

end EAC.ResultI.Count.HP.Path.Relative.Slab
end
