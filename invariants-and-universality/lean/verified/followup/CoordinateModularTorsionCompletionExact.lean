module
public import CoordinateCyclicArrayExact

@[expose] public section
universe u v w

namespace InvariantsUniversality.Coordinates
open scoped Classical DirectSum
noncomputable section

theorem moduloReduction_chain {A : Type*} [AddCommGroup A] {k m n : ℕ}
    (h : k ∣ m) (g : m ∣ n) (z : Modulo A n) :
    moduloReduction A h (moduloReduction A g z) = moduloReduction A (dvd_trans h g) z := by
  obtain ⟨x,rfl⟩ := quotientMod_surjective A n z
  rfl

theorem moduloReduction_natural {A C : Type*} [AddCommGroup A] [AddCommGroup C]
    (f : A →+ C) {m n : ℕ} (h : m ∣ n) (z : Modulo A n) :
    moduloReduction C h (quotientOfHom n f z) = quotientOfHom m f (moduloReduction A h z) := by
  obtain ⟨x,rfl⟩ := quotientMod_surjective A n z
  rfl

def modularCompatible (A : Type*) [AddCommGroup A] :
    AddSubgroup (∀ n : ℕ, Modulo A (Nat.factorial n)) where
  carrier := {x | ∀ a b (h : a ≤ b),
    moduloReduction A (Nat.factorial_dvd_factorial h) (x b) = x a}
  zero_mem' := fun _ _ h => map_zero (moduloReduction A (Nat.factorial_dvd_factorial h))
  add_mem' := by
    intro x y hx hy a b h
    change moduloReduction A (Nat.factorial_dvd_factorial h) (x b + y b) = x a + y a
    rw [map_add,hx a b h,hy a b h]
  neg_mem' := by
    intro x hx a b h
    change moduloReduction A (Nat.factorial_dvd_factorial h) (-x b) = -x a
    rw [map_neg,hx a b h]

abbrev ModularCompletion (A : Type*) [AddCommGroup A] := modularCompatible A

def readModularStage {A : Type*} [AddCommGroup A] (m : ℕ) :
    ModularCompletion A →+ Modulo A (Nat.factorial m) where
  toFun x := x.val m
  map_zero' := rfl
  map_add' _ _ := rfl

def reduceModular {A : Type*} [AddCommGroup A] (m : ℕ) (hm : 0 < m) :
    ModularCompletion A →+ Modulo A m :=
  (moduloReduction A (Nat.dvd_factorial hm le_rfl)).comp (readModularStage m)

theorem reduceModular_late {A : Type*} [AddCommGroup A] (m : ℕ) (hm : 0 < m) {n : ℕ}
    (h : m ≤ n) (z : ModularCompletion A) :
    reduceModular m hm z = moduloReduction A (Nat.dvd_factorial hm h) (z.val n) := by
  change moduloReduction A (Nat.dvd_factorial hm le_rfl) (z.val m) = _
  rw [← z.property m n h, moduloReduction_chain]

def completionMap {A C : Type*} [AddCommGroup A] [AddCommGroup C] (f : A →+ C) :
    ModularCompletion A →+ ModularCompletion C where
  toFun z := ⟨fun n => quotientOfHom (Nat.factorial n) f (z.val n), fun a b h => by
    rw [moduloReduction_natural,z.property a b h]⟩
  map_zero' := Subtype.ext (funext (fun _ => map_zero _))
  map_add' _ _ := Subtype.ext (funext (fun _ => map_add _ _ _))

theorem reduceModular_map {A C : Type*} [AddCommGroup A] [AddCommGroup C] (f : A →+ C)
    (m : ℕ) (hm : 0 < m) (z : ModularCompletion A) :
    reduceModular m hm (completionMap f z) = quotientOfHom m f (reduceModular m hm z) :=
  moduloReduction_natural f (Nat.dvd_factorial hm le_rfl) (z.val m)

def modularTorsion (A : Type*) [AddCommGroup A] : AddSubgroup (ModularCompletion A) where
  carrier := {z | ∃ n : ℕ, 0 < n ∧ n • z = 0}
  zero_mem' := ⟨1,Nat.one_pos,nsmul_zero _⟩
  add_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    refine ⟨a*b, Nat.mul_pos ha hb, ?_⟩
    rw [nsmul_add, Nat.mul_comm a b, mul_smul b a, hx, nsmul_zero,
      Nat.mul_comm b a, mul_smul a b, hy, nsmul_zero, zero_add]
  neg_mem' := by
    rintro x ⟨a,ha,hx⟩
    exact ⟨a,ha, by rw [smul_neg,hx,neg_zero]⟩

def reverseCompletion {A C : Type*} [AddCommGroup A] [AddCommGroup C] (f : A →+ C)
    (hb : ∀ n : ℕ, 0 < n → Function.Bijective (quotientOfHom n f)) : C →+ ModularCompletion A := by
  let e (n : ℕ) (hn : 0 < n) : Modulo A n ≃+ Modulo C n :=
    AddEquiv.ofBijective (quotientOfHom n f) (hb n hn)
  let g (n : ℕ) (hn : 0 < n) : C →+ Modulo A n := (e n hn).symm.toAddMonoidHom.comp (quotientMod C n)
  have he (n : ℕ) (hn : 0 < n) (c : C) : quotientOfHom n f (g n hn c) = quotientMod C n c :=
    (e n hn).apply_symm_apply _
  refine { toFun := fun c => ⟨fun n => g (Nat.factorial n) (Nat.factorial_pos n) c, ?_⟩
           map_zero' := Subtype.ext (funext (fun n => map_zero (g _ (Nat.factorial_pos n))))
           map_add' := fun c d => Subtype.ext (funext (fun n => map_add (g _ (Nat.factorial_pos n)) c d)) }
  intro a b h
  apply (hb (Nat.factorial a) (Nat.factorial_pos a)).1
  rw [← moduloReduction_natural, he _ (Nat.factorial_pos b), he _ (Nat.factorial_pos a),
    moduloReduction_quotient]

theorem reverseCompletion_recover {A C : Type*} [AddCommGroup A] [AddCommGroup C] (f : A →+ C)
    (hb : ∀ n : ℕ, 0 < n → Function.Bijective (quotientOfHom n f))
    (m : ℕ) (hm : 0 < m) (x : C) :
    quotientOfHom m f (reduceModular m hm (reverseCompletion f hb x)) = quotientMod C m x := by
  change quotientOfHom m f (moduloReduction A (Nat.dvd_factorial hm le_rfl)
    ((AddEquiv.ofBijective (quotientOfHom (Nat.factorial m) f) (hb _ (Nat.factorial_pos m))).symm
      (quotientMod C (Nat.factorial m) x))) = _
  rw [← moduloReduction_natural]
  have he := (AddEquiv.ofBijective (quotientOfHom (Nat.factorial m) f)
    (hb _ (Nat.factorial_pos m))).apply_symm_apply (quotientMod C (Nat.factorial m) x)
  change quotientOfHom (Nat.factorial m) f
    ((AddEquiv.ofBijective _ (hb _ (Nat.factorial_pos m))).symm (quotientMod C (Nat.factorial m) x)) = _ at he
  rw [he, moduloReduction_quotient]

theorem clipped_torsion_representative {I : Type*} (o : I → ℕ) (ho : ∀ i, 0 < o i)
    (x : ModularCompletion (CyclicSum o)) (m : ℕ) (hm : 0 < m) (hx : m • x = 0) :
    ∃ b : CyclicSum o, m • b = 0 ∧ quotientMod (CyclicSum o) m b = reduceModular m hm x := by
  let C := CyclicSum o
  obtain ⟨a,ha⟩ := quotientMod_surjective C m (reduceModular m hm x)
  let N := max m (a.support.sup o)
  have hN : m ≤ N := Nat.le_max_left _ _
  obtain ⟨b,hb⟩ := quotientMod_surjective C (Nat.factorial N) (x.val N)
  have e : quotientMod C (Nat.factorial N) (m • b) = quotientMod C (Nat.factorial N) 0 := by
    rw [map_nsmul, hb, map_zero]
    have h := congrArg (readModularStage N) hx
    simpa only [map_nsmul, map_zero, readModularStage, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using h
  obtain ⟨c,hc⟩ := quotientMod_eq_iff.mp e
  rw [sub_zero] at hc
  let S := a.support
  let keep (x : C) : C := x.filter (fun i => i ∈ S)
  refine ⟨keep b, ?_, ?_⟩
  · ext i
    change (m • keep b) i = 0
    rw [DFinsupp.nsmul_apply]
    by_cases hi : i ∈ S
    · unfold keep
      rw [DFinsupp.filter_apply_pos _ hi]
      have hd : o i ∣ Nat.factorial N :=
        Nat.dvd_factorial (ho i) ((Finset.le_sup hi).trans (Nat.le_max_right _ _))
      obtain ⟨k,hk⟩ := hd
      have h := congrArg (fun z : C => z i) hc
      change (Nat.factorial N • c) i = (m • b) i at h
      rw [DFinsupp.nsmul_apply, DFinsupp.nsmul_apply, hk, Nat.mul_comm, mul_smul,
        cyclicCoeff_killed,nsmul_zero] at h
      exact h.symm
    · unfold keep
      rw [DFinsupp.filter_apply_neg _ hi,nsmul_zero]
  · rw [← ha]
    have eq : quotientMod C m b = quotientMod C m a := by
      rw [ha,reduceModular_late m hm hN x, ← hb, moduloReduction_quotient]
    obtain ⟨y,hy⟩ := quotientMod_eq_iff.mp eq
    refine quotientMod_eq_iff.mpr ⟨keep y, ?_⟩
    change m • keep y = keep b-a
    ext i
    change (m • keep y) i = (keep b-a) i
    rw [DFinsupp.nsmul_apply, DirectSum.sub_apply]
    by_cases hi : i ∈ S
    · unfold keep
      rw [DFinsupp.filter_apply_pos _ hi, DFinsupp.filter_apply_pos _ hi]
      have h := congrArg (fun z : C => z i) hy
      change (m • y) i = (b-a) i at h
      exact (DFinsupp.nsmul_apply m y i).symm.trans (h.trans (DirectSum.sub_apply b a i))
    · unfold keep
      rw [DFinsupp.filter_apply_neg _ hi, DFinsupp.filter_apply_neg _ hi,
        DFinsupp.notMem_support_iff.mp hi,nsmul_zero,sub_zero]

end
end InvariantsUniversality.Coordinates
#print axioms InvariantsUniversality.Coordinates.reverseCompletion_recover
#print axioms InvariantsUniversality.Coordinates.clipped_torsion_representative
