module
public import CoordinatePrimaryBasicExact
public import CoordinateTorsionFreeCompletionExact

@[expose] public section
universe u v w

namespace InvariantsUniversality.Coordinates
open scoped Classical BigOperators DirectSum
open InvariantsUniversality.LevelDivision
noncomputable section

def IsTorsionPositive (A : Type*) [AddCommGroup A] : Prop :=
  ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x = 0

def IsPrimaryPower (A : Type*) [AddCommGroup A] (p : PrimeNat) : Prop :=
  ∀ x : A, ∃ n : ℕ, p.val^n • x = 0

theorem power_kills_later {A : Type*} [AddCommGroup A] {p a b : ℕ} (h : a ≤ b)
    {x : A} (hx : p^a • x = 0) : p^b • x = 0 := by
  obtain ⟨k,hk⟩ := pow_dvd_pow p h
  rw [hk, Nat.mul_comm, mul_smul, hx, nsmul_zero]

def primaryPart (A : Type*) [AddCommGroup A] (p : PrimeNat) : AddSubgroup A where
  carrier := {x | ∃ n : ℕ, p.val^n • x = 0}
  zero_mem' := ⟨0,nsmul_zero _⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨max a b, by rw [nsmul_add, power_kills_later (Nat.le_max_left _ _) ha,
      power_kills_later (Nat.le_max_right _ _) hb, add_zero]⟩
  neg_mem' := by
    rintro x ⟨a,ha⟩
    exact ⟨a, by rw [smul_neg, ha, neg_zero]⟩

theorem primaryPart_primary (A : Type*) [AddCommGroup A] (p : PrimeNat) :
    IsPrimaryPower (primaryPart A p) p := by
  intro x
  obtain ⟨n,hn⟩ := x.property
  exact ⟨n,Subtype.ext hn⟩

theorem coprime_nsmul_has_root {A : Type*} [AddCommGroup A] {m d : ℕ} (h : m.Coprime d)
    {x : A} (hx : d • x = 0) : ∃ y : A, m • y = x := by
  refine ⟨m.gcdA d • x, ?_⟩
  have hd : ((d : ℤ)*m.gcdB d) • x = 0 := by
    rw [Int.mul_comm, mul_zsmul, natCast_zsmul, hx, smul_zero]
  calc
    m • (m.gcdA d • x) = ((m : ℤ)*m.gcdA d) • x := by rw [mul_zsmul, natCast_zsmul]
    _ = ((m : ℤ)*m.gcdA d + (d : ℤ)*m.gcdB d) • x := by rw [add_zsmul,hd,add_zero]
    _ = x := by rw [integerBezout h, one_zsmul]

theorem primary_foreign_root {A : Type*} [AddCommGroup A] {p q : PrimeNat}
    (qne : q ≠ p) (k : ℕ) (hA : IsPrimaryPower A q) :
    Function.Surjective (fun x : A => p.val^k • x) := by
  intro x
  obtain ⟨n,hn⟩ := hA x
  have hh : p.val.Coprime q.val := (Nat.coprime_primes p.property q.property).mpr
    (fun e => qne (Subtype.ext e.symm))
  exact coprime_nsmul_has_root (hh.pow k n) hn

theorem primaryPart_mod_injective {A : Type*} [AddCommGroup A] (p : PrimeNat) (k : ℕ) :
    Function.Injective (quotientOfHom (p.val^k) (primaryPart A p).subtype) := by
  intro x y e
  obtain ⟨a,rfl⟩ := quotientMod_surjective (primaryPart A p) (p.val^k) x
  obtain ⟨b,rfl⟩ := quotientMod_surjective (primaryPart A p) (p.val^k) y
  simp only [quotientOfHom_quotient] at e
  obtain ⟨c,hc⟩ := quotientMod_eq_iff.mp e
  have hh : (a-b : primaryPart A p).val = a.val-b.val := rfl
  have hm : c ∈ primaryPart A p := by
    obtain ⟨r,hr⟩ := (a-b : primaryPart A p).property
    refine ⟨r+k, ?_⟩
    rw [pow_add, mul_smul, hc]
    exact hr
  exact quotientMod_eq_iff.mpr ⟨⟨c,hm⟩,Subtype.ext (hc.trans hh.symm)⟩

theorem primaryPart_mod_surjective {A : Type*} [AddCommGroup A]
    (hA : IsTorsionPositive A) (p : PrimeNat) (k : ℕ) :
    Function.Surjective (quotientOfHom (p.val^k) (primaryPart A p).subtype) := by
  intro z
  obtain ⟨x,rfl⟩ := quotientMod_surjective A (p.val^k) z
  obtain ⟨d,hd,hx⟩ := hA x
  let m := p.val^k
  let b := ordCompl[p.val] d
  have hb : p.val^d.factorization p.val * b = d := Nat.ordProj_mul_ordCompl_eq_self d p.val
  have hm : m.Coprime b := (Nat.coprime_ordCompl p.property hd.ne').pow_left k
  let y := ((b : ℤ) * m.gcdB b) • x
  have hy : y ∈ primaryPart A p := by
    refine ⟨d.factorization p.val, ?_⟩
    change p.val^d.factorization p.val • (((b : ℤ) * m.gcdB b) • x) = 0
    rw [Int.mul_comm, mul_zsmul, natCast_zsmul, smul_comm, ← mul_smul, hb, hx, smul_zero]
  refine ⟨quotientMod (primaryPart A p) (p.val^k) ⟨y,hy⟩, ?_⟩
  rw [quotientOfHom_quotient]
  change quotientMod A m y = quotientMod A m x
  have hz : ((m : ℤ)*m.gcdA b) • quotientMod A m x = 0 := by
    rw [Int.mul_comm, mul_zsmul, natCast_zsmul, quotientMod_killed, smul_zero]
  change quotientMod A m (((b : ℤ)*m.gcdB b) • x) = _
  rw [map_zsmul]
  calc
    _ = ((m : ℤ)*m.gcdA b + (b : ℤ)*m.gcdB b) • quotientMod A m x := by
      rw [add_zsmul,hz,zero_add]
    _ = _ := by rw [integerBezout hm,one_zsmul]

theorem primaryPart_mod_bijective {A : Type*} [AddCommGroup A] (hA : IsTorsionPositive A)
    (p : PrimeNat) (k : ℕ) :
    Function.Bijective (quotientOfHom (p.val^k) (primaryPart A p).subtype) :=
  ⟨primaryPart_mod_injective p k, primaryPart_mod_surjective hA p k⟩

theorem directSum_include_primary_mod {G : PrimeNat → Type u} [∀ p, AddCommGroup (G p)]
    (h : ∀ p, IsPrimaryPower (G p) p) (p : PrimeNat) (k : ℕ) :
    Function.Bijective (quotientOfHom (p.val^k) (DirectSum.of G p)) := by
  constructor
  · intro x y e
    obtain ⟨a,rfl⟩ := quotientMod_surjective (G p) (p.val^k) x
    obtain ⟨b,rfl⟩ := quotientMod_surjective (G p) (p.val^k) y
    simp only [quotientOfHom_quotient] at e
    obtain ⟨c,hc⟩ := quotientMod_eq_iff.mp e
    refine quotientMod_eq_iff.mpr ⟨c p, ?_⟩
    have hh := congrArg (fun z : (⨁ p, G p) => z p) hc
    change (p.val^k • c) p = (DirectSum.of G p a - DirectSum.of G p b) p at hh
    rwa [DFinsupp.nsmul_apply, DirectSum.sub_apply, DirectSum.of_eq_same, DirectSum.of_eq_same] at hh
  · intro z
    obtain ⟨x,rfl⟩ := quotientMod_surjective (⨁ p, G p) (p.val^k) z
    have hex (q : PrimeNat) (hne : q ≠ p) (v : G q) : ∃ w : G q, p.val^k • w = -v :=
      primary_foreign_root hne k (h q) (-v)
    let f (q : PrimeNat) (v : G q) : G q :=
      if e : q = p ∨ v = 0 then 0 else (hex q (fun hq => e (Or.inl hq)) v).choose
    have f0 (q : PrimeNat) : f q 0 = 0 := by simp [f]
    let y := x.mapRange f f0
    refine ⟨quotientMod (G p) (p.val^k) (x p), ?_⟩
    rw [quotientOfHom_quotient]
    refine quotientMod_eq_iff.mpr ⟨y, ?_⟩
    change p.val^k • y = DirectSum.of G p (x p) - x
    ext q
    change (p.val^k • y) q = (DirectSum.of G p (x p) - x) q
    rw [DFinsupp.nsmul_apply,DirectSum.sub_apply]
    change p.val^k • f q (x q) = _
    by_cases e : q = p
    · subst q
      simp [f]
    · rw [DirectSum.of_eq_of_ne _ _ _ e, zero_sub]
      by_cases h0 : x q = 0
      · simp [f,h0]
      · have hf : ¬(q=p ∨ x q = 0) := not_or.mpr ⟨e,h0⟩
        simp only [f,dite_eq_right hf]
        exact (hex q e (x q)).choose_spec

end
end InvariantsUniversality.Coordinates
#print axioms InvariantsUniversality.Coordinates.primaryPart_mod_bijective
#print axioms InvariantsUniversality.Coordinates.directSum_include_primary_mod
