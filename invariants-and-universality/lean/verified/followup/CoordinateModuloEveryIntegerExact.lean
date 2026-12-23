module
public import CoordinateBasicGlobalExact
public import CoordinateModularTorsionCompletionExact

@[expose] public section
universe u v w

namespace InvariantsUniversality.Coordinates
open scoped Classical BigOperators DirectSum
open InvariantsUniversality.LevelDivision
noncomputable section

theorem homToR_prime_power {A : Type u} {X : Type v} [AddCommGroup A]
    (hA : TorsionFreeByPositive A) (b : PrimeLiftFamily A X) (p : PrimeNat)
    (k : ℕ) (x : A) :
    reduce X (p.val^k) (Nat.pow_pos p.property.pos) (homToR hA b x) = powerRead hA b p k x := by
  by_cases hk : k = 0
  · subst k
    exact Subsingleton.elim (α := Residues X 1) _ _
  · let n := p.val^k
    have hn : 0 < n := Nat.pow_pos p.property.pos
    let N := Nat.factorial n
    have hN : 0 < N := Nat.factorial_pos n
    have hd : p.val^k ∣ N := Nat.dvd_factorial hn le_rfl
    let q : N.primeFactors := ⟨p.val,p.property.mem_primeFactors
      ((show p.val ∣ p.val^k from dvd_pow_self _ hk).trans hd) hN.ne'⟩
    have hle := (p.property.pow_dvd_iff_le_factorization hN.ne').mp hd
    have hr := reduceResidues_trans (pow_dvd_pow p.val hle) (primeFactorPow_dvd N hN q)
      (gluedRead hA b N hN x)
    change reduceResidues X hd (gluedRead hA b N hN x) = _
    rw [← hr]
    exact (congrArg (reduceResidues X (pow_dvd_pow p.val hle)) (gluedRead_spec hA b N hN x q)).trans
      (powerRead_reduce hA b p hle x)

abbrev U (X : Type u) := modularTorsion (B X)

def toBasicCompletion {A : Type u} [AddCommGroup A] (hA : IsTorsionPositive A) :
    A →+ ModularCompletion (BasicSum A) :=
  reverseCompletion (basicMap A) (fun _n hn =>
    quotientOfHom_bijective_of_primes _ (basicMap_mod_primePower hA) hn)

theorem toBasicCompletion_recover {A : Type u} [AddCommGroup A] (hA : IsTorsionPositive A)
    {m : ℕ} (hm : 0 < m) (x : A) :
    quotientOfHom m (basicMap A) (reduceModular m hm (toBasicCompletion hA x)) =
      quotientMod A m x :=
  reverseCompletion_recover _ _ m hm x

def torsionHomToU {A X : Type u} [AddCommGroup A] (hA : IsTorsionPositive A)
    (small : Cardinal.mk A ≤ Cardinal.mk X) : A →+ U X :=
  ((completionMap (basicToB small)).comp (toBasicCompletion hA)).codRestrict _ (fun x => by
    obtain ⟨n,hn,hx⟩ := hA x
    exact ⟨n,hn, by rw [← map_nsmul,hx,map_zero]⟩)

theorem torsionHomToU_readback {A X : Type u} [AddCommGroup A] (hA : IsTorsionPositive A)
    (small : Cardinal.mk A ≤ Cardinal.mk X) {m : ℕ} (hm : 0 < m) (x : A) :
    reduceModular m hm (torsionHomToU hA small x).val =
      quotientOfHom m (basicToB small) ((basicModuloEquiv hA m hm).symm (quotientMod A m x)) := by
  change reduceModular m hm (completionMap (basicToB small) (toBasicCompletion hA x)) = _
  rw [reduceModular_map]
  congr 1
  apply (basicModuloEquiv hA m hm).injective
  rw [AddEquiv.apply_symm_apply]
  exact toBasicCompletion_recover hA hm x

theorem torsionBasic_clipped_rep {A : Type u} [AddCommGroup A] (hA : IsTorsionPositive A)
    {m : ℕ} (hm : 0 < m) (x : A) (hx : m • x = 0) :
    ∃ b : BasicSum A, m • b = 0 ∧
      quotientMod (BasicSum A) m b = reduceModular m hm (toBasicCompletion hA x) := by
  let e := flatBasicEquiv A
  let y := toBasicCompletion hA x
  let z := completionMap e.toAddMonoidHom y
  have hz : m • z = 0 := by
    change m • (completionMap e.toAddMonoidHom).comp (toBasicCompletion hA) x = _
    rw [← map_nsmul, hx, map_zero]
  obtain ⟨b,hb,hbmod⟩ := clipped_torsion_representative (flatBasicOrder (A:=A))
    (fun i => Nat.pow_pos i.1.property.pos) z m hm hz
  refine ⟨e.symm b, ?_, ?_⟩
  · rw [← map_nsmul,hb,map_zero]
  · have h := congrArg (quotientOfHom m e.symm.toAddMonoidHom) hbmod
    rw [quotientOfHom_quotient] at h
    change quotientMod (BasicSum A) m (e.symm b) =
      quotientOfHom m e.symm.toAddMonoidHom (reduceModular m hm (completionMap e.toAddMonoidHom y)) at h
    rw [reduceModular_map, ← AddMonoidHom.comp_apply, ← quotientOfHom_comp] at h
    have he : e.symm.toAddMonoidHom.comp e.toAddMonoidHom = AddMonoidHom.id _ := by
      apply AddMonoidHom.ext
      exact fun t => e.symm_apply_apply t
    rw [he] at h
    obtain ⟨a,ha⟩ := quotientMod_surjective (BasicSum A) m (reduceModular m hm y)
    rw [← ha] at h ⊢
    exact h

theorem torsion_clipped_joint_rep {A X : Type u} [AddCommGroup A] (hA : IsTorsionPositive A)
    (small : Cardinal.mk A ≤ Cardinal.mk X) {m : ℕ} (hm : 0 < m) (x : A) (hx : m • x = 0) :
    ∃ b : BasicSum A, m • b = 0 ∧ m • basicMap A b = 0 ∧
      quotientMod A m (basicMap A b) = quotientMod A m x ∧
      quotientMod (B X) m (basicToB small b) = reduceModular m hm (torsionHomToU hA small x).val := by
  obtain ⟨b,hkill,hb⟩ := torsionBasic_clipped_rep hA hm x hx
  refine ⟨b,hkill, by rw [← map_nsmul,hkill,map_zero], ?_, ?_⟩
  · rw [← quotientOfHom_quotient, hb,toBasicCompletion_recover]
  · change quotientMod (B X) m (basicToB small b) =
      reduceModular m hm (completionMap (basicToB small) (toBasicCompletion hA x))
    rw [reduceModular_map, ← hb, quotientOfHom_quotient]

theorem quotientEquiv_bijective {A C : Type*} [AddCommGroup A] [AddCommGroup C]
    (m : ℕ) (e : A ≃+ C) : Function.Bijective (quotientOfHom m e.toAddMonoidHom) := by
  have h (x : Modulo A m) : quotientOfHom m e.symm.toAddMonoidHom
      (quotientOfHom m e.toAddMonoidHom x) = x := by
    obtain ⟨a,rfl⟩ := quotientMod_surjective A m x
    simp only [quotientOfHom_quotient, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
  refine ⟨Function.LeftInverse.injective h, ?_⟩
  intro z
  obtain ⟨c,rfl⟩ := quotientMod_surjective C m z
  refine ⟨quotientMod A m (e.symm c), ?_⟩
  rw [quotientOfHom_quotient, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]

theorem basicSubgroup_modulo {A : Type u} [AddCommGroup A] (hA : IsTorsionPositive A)
    (m : ℕ) (hm : 0 < m) :
    Function.Bijective (quotientOfHom m (basicSubgroup A).subtype) := by
  let e := basicSubgroupEquiv hA
  have h := quotientEquiv_bijective m e
  have e' : (basicSubgroup A).subtype.comp e.toAddMonoidHom = basicMap A := rfl
  have hb : Function.Bijective ((quotientOfHom m (basicSubgroup A).subtype).comp
      (quotientOfHom m e.toAddMonoidHom)) := by
    rw [← quotientOfHom_comp, e']
    exact quotientOfHom_bijective_of_primes _ (basicMap_mod_primePower hA) hm
  constructor
  · intro x y he
    obtain ⟨a,rfl⟩ := h.2 x
    obtain ⟨b,rfl⟩ := h.2 y
    exact congrArg (quotientOfHom m e.toAddMonoidHom) (hb.1 he)
  · intro z
    obtain ⟨a,ha⟩ := hb.2 z
    exact ⟨quotientOfHom m e.toAddMonoidHom a,ha⟩

theorem torsion_basic_subgroup_coordinates (A X : Type u) [AddCommGroup A]
    (hA : IsTorsionPositive A) (small : Cardinal.mk A ≤ Cardinal.mk X) :
    (∀ m : ℕ, 0 < m → Function.Bijective (quotientOfHom m (basicSubgroup A).subtype)) ∧
    (∃ r : B X →+ BasicSum A, Function.LeftInverse r (basicToB small)) ∧
    (∀ (m : ℕ) (hm : 0 < m) (t : A), m • t = 0 →
      ∃ b : basicSubgroup A, m • b = 0 ∧
        quotientMod A m b.val = quotientMod A m t ∧
        quotientMod (B X) m (basicToB small ((basicSubgroupEquiv hA).symm b)) =
          reduceModular m hm (torsionHomToU hA small t).val) := by
  refine ⟨basicSubgroup_modulo hA,basicToB_has_retract small, ?_⟩
  intro m hm t ht
  obtain ⟨b,hb,_,hr,hU⟩ := torsion_clipped_joint_rep hA small hm t ht
  let e := basicSubgroupEquiv hA
  refine ⟨e b, by rw [← map_nsmul,hb,map_zero], hr, ?_⟩
  rw [e.symm_apply_apply]
  exact hU

end
end InvariantsUniversality.Coordinates
#print axioms InvariantsUniversality.Coordinates.homToR_prime_power
#print axioms InvariantsUniversality.Coordinates.torsionHomToU_readback
#print axioms InvariantsUniversality.Coordinates.torsion_basic_subgroup_coordinates
