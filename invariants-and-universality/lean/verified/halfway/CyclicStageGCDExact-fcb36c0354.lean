module
public import CoordinateLiteralPrimeBasisExact
public import Mathlib.Data.Int.GCD

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical DirectSum
open Function InvariantsUniversality.Coordinates IU.Root.Ch17.JointGroups
noncomputable section

def gcdOrders {I : Type*} (o : I → ℕ) (m : ℕ) (i : I) := Nat.gcd m (o i)

theorem cyclicNatDivKill {n m : ℕ} (h : n ∣ m) (x : IntCyclic n) : m • x = 0 := by
  obtain ⟨a,rfl⟩ := h
  rw [Nat.mul_comm,mul_smul,cyclicCoeff_killed,nsmul_zero]

def gcdCyclicReduction {I : Type*} (o : I → ℕ) (m : ℕ) :
    CyclicSum o →+ CyclicSum (gcdOrders o m) :=
  cyclicAssemble (cyclicGenerator (gcdOrders o m)) (fun i => by
    unfold cyclicGenerator
    rw [← map_nsmul]
    have e : gcdOrders o m i ∣ o i := Nat.gcd_dvd_right _ _
    rw [cyclicNatDivKill e,map_zero])

theorem gcdCyclicReduction_gen {I : Type*} (o : I → ℕ) (m : ℕ) (i : I) :
    gcdCyclicReduction o m (cyclicGenerator o i) = cyclicGenerator (gcdOrders o m) i :=
  cyclicAssemble_generator _ _ _

theorem gcdCyclicReduction_pack {I : Type*} (o : I → ℕ) (m : ℕ) (c : I →₀ ℤ) :
    gcdCyclicReduction o m (cyclicPack o c) = cyclicPack (gcdOrders o m) c :=
  cyclicAssemble_pack _ _ _

theorem gcdCyclicReduction_surjective {I : Type*} (o : I → ℕ) (m : ℕ) :
    Surjective (gcdCyclicReduction o m) := by
  intro x
  obtain ⟨c,rfl⟩ := cyclicPack_surjective (gcdOrders o m) x
  exact ⟨cyclicPack o c,gcdCyclicReduction_pack o m c⟩

theorem gcdCyclicReduction_kills {I : Type*} (o : I → ℕ) (m : ℕ) (x : CyclicSum o) :
    gcdCyclicReduction o m (m • x) = 0 := by
  rw [map_nsmul]
  ext i
  rw [cyclicSum_nsmul_apply,DFinsupp.zero_apply]
  exact cyclicNatDivKill (Nat.gcd_dvd_left m (o i)) _

theorem gcdCyclicReduction_kernel {I : Type*} (o : I → ℕ) (m : ℕ)
    (x : CyclicSum o) : gcdCyclicReduction o m x = 0 ↔ ∃ y : CyclicSum o, m • y = x := by
  constructor
  · obtain ⟨c,rfl⟩ := cyclicPack_surjective o x
    intro hc
    rw [gcdCyclicReduction_pack] at hc
    have hdiv (i : I) : (gcdOrders o m i : ℤ) ∣ c i := by
      have h := congrArg (fun z : CyclicSum (gcdOrders o m) => z i) hc
      rw [cyclicPack_apply,DFinsupp.zero_apply] at h
      have hh : c i ∈ AddSubgroup.zmultiples (gcdOrders o m i : ℤ) :=
        (QuotientAddGroup.eq_zero_iff (c i)).mp h
      obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hh
      exact ⟨z,by simpa only [zsmul_eq_mul,Int.cast_id,mul_comm] using hz.symm⟩
    let step (i : I) (d : ℤ) := Nat.gcdA m (o i) * (d / (gcdOrders o m i : ℤ))
    let z := finsuppAddEquivDFinsupp.symm
      (DFinsupp.mapRange step (fun i => by simp [step]) (finsuppAddEquivDFinsupp c))
    refine ⟨cyclicPack o z,?_⟩
    ext i
    rw [cyclicSum_nsmul_apply,cyclicPack_apply,cyclicPack_apply]
    have eqz : z i = step i (c i) := rfl
    rw [eqz]
    let k := c i / (gcdOrders o m i : ℤ)
    have hk : k * (gcdOrders o m i : ℤ) = c i := Int.ediv_mul_cancel (hdiv i)
    have hg : (gcdOrders o m i : ℤ) = (m : ℤ) * Nat.gcdA m (o i) + o i * Nat.gcdB m (o i) :=
      Nat.gcd_eq_gcd_ab _ _
    have e : c i = (m : ℤ) * (Nat.gcdA m (o i) * k) + (o i : ℤ) * (Nat.gcdB m (o i) * k) := by
      rw [← hk,hg]
      ring
    have hzero : ((((o i : ℤ) * (Nat.gcdB m (o i) * k)) : ℤ) : IntCyclic (o i)) = 0 := by
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨Nat.gcdB m (o i) * k,by simp [mul_comm]⟩
    change m • ((Nat.gcdA m (o i) * k : ℤ) : IntCyclic (o i)) = (c i : IntCyclic (o i))
    rw [e,QuotientAddGroup.mk_add,hzero,add_zero]
    rw [intCyclicCoe_as_zsmul,intCyclicCoe_as_zsmul,← natCast_zsmul]
    simp only [smul_smul]
  · rintro ⟨y,rfl⟩
    exact gcdCyclicReduction_kills o m y

def gcdCyclicQuotientMap {I : Type*} (o : I → ℕ) (m : ℕ) :
    Modulo (CyclicSum o) m →+ CyclicSum (gcdOrders o m) :=
  QuotientAddGroup.lift _ (gcdCyclicReduction o m) (fun a ⟨b,hb⟩ => by
    apply AddMonoidHom.mem_ker.mpr
    rw [← hb]
    exact gcdCyclicReduction_kills o m b)

@[simp] theorem gcdCyclicQuotientMap_eval {I : Type*} (o : I → ℕ) (m : ℕ) (a : CyclicSum o) :
    gcdCyclicQuotientMap o m (quotientMod (CyclicSum o) m a) = gcdCyclicReduction o m a := rfl

def gcdCyclicQuotientEquiv {I : Type*} (o : I → ℕ) (m : ℕ) :
    Modulo (CyclicSum o) m ≃+ CyclicSum (gcdOrders o m) :=
  AddEquiv.ofBijective (gcdCyclicQuotientMap o m) (by
    refine ⟨?_,?_⟩
    · intro x y he
      obtain ⟨a,rfl⟩ := quotientMod_surjective _ m x
      obtain ⟨b,rfl⟩ := quotientMod_surjective _ m y
      simp only [gcdCyclicQuotientMap_eval] at he
      apply quotientMod_eq_iff.mpr
      apply (gcdCyclicReduction_kernel o m (a-b)).mp
      rw [map_sub,he,sub_self]
    · intro x
      obtain ⟨a,ha⟩ := gcdCyclicReduction_surjective o m x
      exact ⟨quotientMod _ _ a,ha⟩)

end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.gcdCyclicQuotientEquiv
