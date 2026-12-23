module
public import JointGroupsBoundedTensorShapeExact

@[expose] public section
open scoped Cardinal commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem nsmul_zero_of_dvd {A : Type u} [AddMonoid A] {n m : ℕ} {x : A} (h : n • x = 0) (d : n ∣ m) :
    m • x = 0 := by
  obtain ⟨k,rfl⟩ := d
  rw [mul_comm n k,mul_smul,h,nsmul_zero]

section PairingBounds
variable {L R D E : Type u} [AddCommGroup L] [AddCommGroup R] [AddCommGroup D] [AddCommGroup E]
variable (T : L →+ R →+ D)

theorem passivePairing_card {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (hL : Cardinal.mk L ≤ b) (hR : Cardinal.mk R ≤ b) (hD : Cardinal.mk D ≤ b) (hE : Cardinal.mk E ≤ b) :
    Cardinal.mk (PairingGroup (passiveTensor (E:=E) T)) ≤ b := by
  let X : PairingGroup (passiveTensor (E:=E) T) ≃ (L × R) × (D × E) :=
    ⟨fun x => ((x.left,x.right),x.center),fun x => ⟨x.1.1,x.1.2,x.2⟩,fun _ => rfl,fun _ => rfl⟩
  simp only [Cardinal.mk_congr X,Cardinal.mk_prod,Cardinal.lift_id]
  exact (mul_le_mul' ((mul_le_mul' hL hR).trans_eq (Cardinal.mul_eq_self hb))
    ((mul_le_mul' hD hE).trans_eq (Cardinal.mul_eq_self hb))).trans_eq (Cardinal.mul_eq_self hb)

theorem passivePairing_derived_killed {n : ℕ} (hL : ∀ x : L, n • x = 0) :
    ExponentDivides n (commutator (PairingGroup (passiveTensor (E:=E) T))) := by
  let i : Multiplicative (killedBy D n) →* PairingGroup (passiveTensor (E:=E) T) :=
    (PairingGroup.activeCenter T).comp (killedBy D n).subtype.toMultiplicative
  have hk (x : L) (y : R) : n • T x y = 0 := by
    rw [← AddMonoidHom.nsmul_apply,← map_nsmul,hL,map_zero]
    rfl
  have hc : commutator (PairingGroup (passiveTensor (E:=E) T)) ≤ i.range := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    let z := T x.left y.right - T y.left x.right
    have hz : n • z = 0 := by rw [nsmul_sub,hk,hk,sub_zero]
    refine ⟨Multiplicative.ofAdd (⟨z,mem_killedBy.mpr hz⟩ : killedBy D n),?_⟩
    rw [PairingGroup.commutator_coordinates]
    refine PairingGroup.extensionality ?_ ?_ ?_
    · rfl
    · rfl
    change (z,(0 : E)) = (T x.left y.right,0) - (T y.left x.right,0)
    apply Prod.ext
    · rfl
    · exact (sub_zero (0 : E)).symm
  intro w
  obtain ⟨x,hx⟩ := hc w.property
  have ht : x^n = 1 := Subtype.ext (mem_killedBy.mp x.toAdd.property)
  apply Subtype.ext
  change w.val^n = 1
  rw [← hx,← map_pow,ht,map_one]

variable {n e : ℕ} (hL : ∀ x : L, n • x = 0) (he : n ∣ e)

abbrev BoundedSlice := PairingGroup.torsionSlice (t:=passiveTensor (E:=E) T) e
  (fun x => nsmul_zero_of_dvd (hL x) he)

theorem boundedSlice_iff (hR : ∀ x : R, n • x = 0) (hc : n ∣ e.choose 2)
    (x : PairingGroup (passiveTensor (E:=E) T)) :
    x ∈ BoundedSlice (E:=E) T hL he ↔ x ^ e = 1 := by
  have hk : n • passiveTensor (E:=E) T x.left x.right = 0 := by
    rw [← AddMonoidHom.nsmul_apply,← map_nsmul,hL,map_zero]
    rfl
  have hh : e.choose 2 • passiveTensor (E:=E) T x.left x.right = 0 := nsmul_zero_of_dvd hk hc
  have hz : (x ^ e).center = e • x.center := by
    rw [PairingGroup.pow_center,hh,add_zero]
  constructor
  · intro h
    exact PairingGroup.extensionality ((PairingGroup.pow_left x e).trans (nsmul_zero_of_dvd (hL _) he))
      ((PairingGroup.pow_right x e).trans (nsmul_zero_of_dvd (hR _) he)) (hz.trans h)
  · intro h
    exact hz.symm.trans (congrArg PairingGroup.center h)

theorem boundedSlice_exponent (hR : ∀ x : R, n • x = 0) (hc : n ∣ e.choose 2) :
    ExponentDivides e (BoundedSlice (E:=E) T hL he) :=
  fun x => Subtype.ext ((boundedSlice_iff T hL he hR hc x.val).mp x.property)
end PairingBounds

#print axioms passivePairing_derived_killed
#print axioms boundedSlice_iff
end
end IU.Root.Ch17.JointGroups
