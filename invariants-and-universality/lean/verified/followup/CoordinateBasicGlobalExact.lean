module
public import CoordinatePrimaryAssemblyExact
public import JointGroupsPureCyclicBankExact

@[expose] public section
universe u v w

namespace InvariantsUniversality.Coordinates
open scoped Classical BigOperators DirectSum
open IU.Root.Ch17.JointGroups
noncomputable section

def primaryData (A : Type u) [AddCommGroup A] (p : PrimeNat) :
    AdaptedPrimeLift (primaryPart A p) p.val := adaptedPrimeBasis p.val (primaryPart_primary A p)

abbrev BasicPrimary (A : Type u) [AddCommGroup A] (p : PrimeNat) := (primaryData A p).OrderSum

abbrev BasicSum (A : Type u) [AddCommGroup A] := ⨁ p : PrimeNat, BasicPrimary A p

def basicPrimaryMap (A : Type u) [AddCommGroup A] (p : PrimeNat) :
    BasicPrimary A p →+ A := (primaryPart A p).subtype.comp (primaryData A p).hom

def basicMap (A : Type u) [AddCommGroup A] : BasicSum A →+ A :=
  DirectSum.toAddMonoid (basicPrimaryMap A)

theorem basicPrimary_isPrimary (A : Type u) [AddCommGroup A] (p : PrimeNat) :
    IsPrimaryPower (BasicPrimary A p) p := by
  intro x
  classical
  let b := primaryData A p
  let k := x.support.sup b.degree
  refine ⟨k, ?_⟩
  ext i
  change (p.val^k • x) i = 0
  rw [DFinsupp.nsmul_apply]
  by_cases hi : i ∈ x.support
  · exact power_kills_later (Finset.le_sup hi : b.degree i ≤ k) (cyclicCoeff_killed (x i))
  · rw [DFinsupp.notMem_support_iff.mp hi,nsmul_zero]

theorem quotientOfHom_comp {A C D : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D]
    (m : ℕ) (g : C →+ D) (f : A →+ C) :
    quotientOfHom m (g.comp f) = (quotientOfHom m g).comp (quotientOfHom m f) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a,rfl⟩ := quotientMod_surjective A m x
  rfl

theorem basicPrimaryMap_mod_bijective {A : Type u} [AddCommGroup A] (hA : IsTorsionPositive A)
    (p : PrimeNat) (k : ℕ) :
    Function.Bijective (quotientOfHom (p.val^k) (basicPrimaryMap A p)) := by
  unfold basicPrimaryMap
  rw [quotientOfHom_comp]
  exact (primaryPart_mod_bijective hA p k).comp ((primaryData A p).hom_bijective_mod_powers k)

theorem basicMap_mod_primePower {A : Type u} [AddCommGroup A] (hA : IsTorsionPositive A)
    (p : PrimeNat) (k : ℕ) :
    Function.Bijective (quotientOfHom (p.val^k) (basicMap A)) := by
  have h₀ := directSum_include_primary_mod (basicPrimary_isPrimary A) p k
  have h₁ := basicPrimaryMap_mod_bijective hA p k
  have e : (basicMap A).comp (DirectSum.of (BasicPrimary A) p) = basicPrimaryMap A p := by
    ext x
    exact DirectSum.toAddMonoid_of _ _ _
  have h : Function.Bijective ((quotientOfHom (p.val^k) (basicMap A)).comp
      (quotientOfHom (p.val^k) (DirectSum.of (BasicPrimary A) p))) := by
    rw [← quotientOfHom_comp, e]
    exact h₁
  constructor
  · intro x y hx
    obtain ⟨a,rfl⟩ := h₀.2 x
    obtain ⟨b,rfl⟩ := h₀.2 y
    exact congrArg (quotientOfHom (p.val^k) (DirectSum.of (BasicPrimary A) p)) (h.1 hx)
  · intro z
    obtain ⟨a,ha⟩ := h.2 z
    exact ⟨quotientOfHom (p.val^k) (DirectSum.of (BasicPrimary A) p) a,ha⟩

theorem quotientOfHom_bijective_of_primes {A C : Type*} [AddCommGroup A] [AddCommGroup C]
    (f : A →+ C) (h : ∀ p : PrimeNat, ∀ k, Function.Bijective (quotientOfHom (p.val^k) f))
    {n : ℕ} (hn : 0 < n) : Function.Bijective (quotientOfHom n f) := by
  constructor
  · intro a b e
    apply (primeCRT A n hn).injective
    funext p
    apply (h (modPrimeIndex n p) (n.factorization p.val)).1
    rw [← primeCRT_natural, ← primeCRT_natural, e]
  · intro a
    let g (p : n.primeFactors) :=
      ((h (modPrimeIndex n p) (n.factorization p.val)).2 (primeCRT C n hn a p)).choose
    refine ⟨(primeCRT A n hn).symm g, (primeCRT C n hn).injective ?_⟩
    funext p
    rw [primeCRT_natural, (primeCRT A n hn).apply_symm_apply]
    exact ((h (modPrimeIndex n p) (n.factorization p.val)).2 (primeCRT C n hn a p)).choose_spec

def basicModuloEquiv {A : Type u} [AddCommGroup A] (hA : IsTorsionPositive A)
    (n : ℕ) (hn : 0 < n) : Modulo (BasicSum A) n ≃+ Modulo A n :=
  AddEquiv.ofBijective (quotientOfHom n (basicMap A))
    (quotientOfHom_bijective_of_primes _ (basicMap_mod_primePower hA) hn)

theorem basicMap_injective {A : Type u} [AddCommGroup A] (hA : IsTorsionPositive A) :
    Function.Injective (basicMap A) := by
  rw [← AddMonoidHom.ker_eq_bot_iff]
  apply bot_unique
  intro x hx
  change x = 0
  have ht : basicMap A x = 0 := AddMonoidHom.mem_ker.mp hx
  ext p i
  let k := (primaryData A p).degree i
  have he : quotientMod (BasicSum A) (p.val^k) x = quotientMod (BasicSum A) (p.val^k) 0 := by
    apply (basicMap_mod_primePower hA p k).1
    simp [quotientOfHom_quotient,ht]
  obtain ⟨y,hy⟩ := quotientMod_eq_iff.mp he
  rw [sub_zero] at hy
  have hh := congrArg (fun z : BasicSum A => (z p) i) hy
  change (p.val^k • y) p i = x p i at hh
  rw [DFinsupp.nsmul_apply, DFinsupp.nsmul_apply, cyclicCoeff_killed] at hh
  exact hh.symm

def basicSubgroup (A : Type u) [AddCommGroup A] : AddSubgroup A :=
  (basicMap A).range

def basicSubgroupEquiv {A : Type u} [AddCommGroup A] (hA : IsTorsionPositive A) :
    BasicSum A ≃+ basicSubgroup A :=
  AddEquiv.ofBijective (basicMap A).rangeRestrict
    ⟨fun _ _ e => basicMap_injective hA (congrArg Subtype.val e), fun ⟨_,⟨x,rfl⟩⟩ => ⟨x,rfl⟩⟩

theorem primaryData_index_small (A : Type u) [AddCommGroup A] (p : PrimeNat) :
    Cardinal.mk (primaryData A p).index ≤ Cardinal.mk A := by
  let P := primaryPart A p
  let S := projectedPrimeGroup P p.val
  let M := filteredIndex S (projectedPrimeGroup_mono p.val) (projectedPrimeGroup_zero p.val)
  change Cardinal.mk M ≤ Cardinal.mk A
  have h₁ : Cardinal.mk M ≤ Cardinal.mk (Modulo P p.val) :=
    Cardinal.mk_le_of_injective (Subtype.val_injective (p:=M))
  exact h₁.trans ((Cardinal.mk_le_of_surjective (quotientMod_surjective P p.val)).trans
    (Cardinal.mk_le_of_injective Subtype.val_injective))

abbrev BIndex (X : Type u) := PrimeNat × ({n : ℕ // 0 < n} × X)
def BOrder {X : Type u} (i : BIndex X) : ℕ := i.1.val ^ i.2.1.val
abbrev B (X : Type u) := CyclicSum (BOrder (X := X))

abbrev FlatBasicIndex (A : Type u) [AddCommGroup A] := Σ p : PrimeNat, (primaryData A p).index
def flatBasicOrder {A : Type u} [AddCommGroup A] (i : FlatBasicIndex A) : ℕ :=
  i.1.val ^ (primaryData A i.1).degree i.2

def flatBasicEquiv (A : Type u) [AddCommGroup A] : BasicSum A ≃+ CyclicSum (flatBasicOrder (A:=A)) :=
  DirectSum.sigmaCurryEquiv.symm

def basicTaskLabel {A X : Type u} [AddCommGroup A] (h : Cardinal.mk A ≤ Cardinal.mk X) (p : PrimeNat) :
    (primaryData A p).index ↪ X :=
  ((Cardinal.le_def _ _).mp ((primaryData_index_small A p).trans h)).some

def sameOrderLabels {A X : Type u} [AddCommGroup A] (h : Cardinal.mk A ≤ Cardinal.mk X) :
    FlatBasicIndex A ↪ BIndex X where
  toFun i :=
    (i.1, ⟨(primaryData A i.1).degree i.2, (primaryData A i.1).pos i.2⟩, basicTaskLabel h i.1 i.2)
  inj' := by
    rintro ⟨p,i⟩ ⟨q,j⟩ hq
    have e : p = q := congrArg Prod.fst hq
    subst q
    have e' : i = j := (basicTaskLabel h p).injective (congrArg (fun z => z.2.2) hq)
    rw [e']

def basicToB {A X : Type u} [AddCommGroup A] (h : Cardinal.mk A ≤ Cardinal.mk X) :
    BasicSum A →+ B X :=
  (cyclicReindex (sameOrderLabels h) (fun _ => rfl)).comp (flatBasicEquiv A).toAddMonoidHom

theorem basicToB_has_retract {A X : Type u} [AddCommGroup A] (h : Cardinal.mk A ≤ Cardinal.mk X) :
    ∃ r : B X →+ BasicSum A, Function.LeftInverse r (basicToB h) := by
  obtain ⟨r,hr⟩ := cyclicReindex_splits (sameOrderLabels h)
    (n:=flatBasicOrder (A:=A)) (m:=BOrder (X:=X)) (fun _ => rfl)
  exact ⟨(flatBasicEquiv A).symm.toAddMonoidHom.comp r, fun z =>
    (congrArg (flatBasicEquiv A).symm (hr (flatBasicEquiv A z))).trans
      ((flatBasicEquiv A).symm_apply_apply z)⟩

end
end InvariantsUniversality.Coordinates
#print axioms InvariantsUniversality.Coordinates.basicModuloEquiv
#print axioms InvariantsUniversality.Coordinates.basicSubgroupEquiv
#print axioms InvariantsUniversality.Coordinates.basicToB_has_retract
