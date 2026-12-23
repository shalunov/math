module
public import JointGroupsPrimeColorExact

@[expose] public section
open scoped Cardinal DirectSum commutatorElement Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

section Receiver
variable {L R D E : Type u} [AddCommGroup L] [AddCommGroup R] [AddCommGroup D] [AddCommGroup E]
variable (p : ℕ) (T : L →+ R →+ D) (hL : ∀ x : L, p • x = 0)

abbrev PrimeSlice := PairingGroup.torsionSlice (t:=passiveTensor (E:=E) T) p hL

theorem primeSlice_derived_le (hp : Odd p) (hR : ∀ x : R, p • x = 0)
    (hD : Cardinal.mk (killedBy D p) ≤ p) :
    Cardinal.mk (commutator (PrimeSlice (E:=E) p T hL)) ≤ p := by
  let S := PrimeSlice (E:=E) p T hL
  obtain ⟨d,hd⟩ := PairingGroup.passive_derived_fits (E:=E) T
  let f := d.comp (commutatorMap S.subtype)
  have hf : Function.Injective f := hd.comp (commutatorMap_injective S.subtype Subtype.val_injective)
  let fA : Additive (commutator S) →+ D := f.toAdditive
  have hk (x : Additive (commutator S)) : fA x ∈ killedBy D p := by
    apply mem_killedBy.mpr
    have hx : p • x = 0 := Subtype.ext (PairingGroup.slice_exponent hp hL hR x.toMul.val)
    exact (map_nsmul fA p x).symm.trans ((congrArg fA hx).trans (map_zero fA))
  let j := fA.codRestrict (killedBy D p) hk
  exact (Cardinal.mk_le_of_injective (f:=j) (fun _ _ h => hf (congrArg Subtype.val h))).trans hD

theorem primeSlice_size {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (hLC : Cardinal.mk L ≤ b) (hRC : Cardinal.mk R ≤ b)
    (hDC : Cardinal.mk D ≤ b) (hEC : Cardinal.mk E ≤ b) :
    Cardinal.mk (PrimeSlice (E:=E) p T hL) ≤ b := by
  apply (Cardinal.mk_subtype_le _).trans
  let e : PairingGroup (passiveTensor (E:=E) T) ≃ (L × R) × (D × E) :=
    ⟨fun x => ((x.left,x.right),x.center),fun x => ⟨x.1.1,x.1.2,x.2⟩,fun _ => rfl,fun _ => rfl⟩
  simp only [Cardinal.mk_congr e,Cardinal.mk_prod,Cardinal.lift_id]
  exact (mul_le_mul'
    ((mul_le_mul' hLC hRC).trans_eq (Cardinal.mul_eq_self hb))
    ((mul_le_mul' hDC hEC).trans_eq (Cardinal.mul_eq_self hb))).trans_eq (Cardinal.mul_eq_self hb)

theorem normalGroup_primeTensor {G : Type u} [Group G] {b : Cardinal.{u}} (h : Cardinal.mk G ≤ b)
    (hc : ClassTwo G) (he : ExponentDivides p G) (hd : Cardinal.mk (commutator G) ≤ p) :
    (normalGroup G h).isPrimeTensor p := by
  refine ⟨normalGroup_classTwo h hc,?_⟩
  let : Group (normalGroup G h).verts := (normalGroup G h).group
  let e := normalGroupIso h
  exact ⟨exponent_map e.toMonoidHom e.surjective he,
    (Cardinal.mk_le_of_injective (commutatorMap_injective e.symm.toMonoidHom e.symm.injective)).trans hd⟩

def primeSliceCode {b : Cardinal.{u}} (hp : Odd p) (hR : ∀ x : R, p • x = 0)
    (hD : Cardinal.mk (killedBy D p) ≤ p) (hs : Cardinal.mk (PrimeSlice (E:=E) p T hL) ≤ b) :
    PrimeTensorCode b p :=
  ⟨normalGroup _ hs,normalGroup_primeTensor p hs
    (classTwo_of_embedding (PrimeSlice (E:=E) p T hL).subtype Subtype.val_injective PairingGroup.classTwo)
    (PairingGroup.slice_exponent hp hL hR) (primeSlice_derived_le p T hL hp hR hD)⟩

theorem embeds_in_primeSlice {G : Type u} [Group G] (hp : Odd p) (he : ExponentDivides p G)
    (hR : ∀ x : R, p • x = 0) (f : G →* PairingGroup (passiveTensor (E:=E) T))
    (hf : Function.Injective f) :
    ∃ g : G →* PrimeSlice (E:=E) p T hL, Function.Injective g := by
  have hmem (x : G) : f x ∈ PrimeSlice (E:=E) p T hL := (PairingGroup.torsionSlice_iff hp hL hR _).mpr (by
    rw [← map_pow,he x,map_one])
  exact ⟨f.codRestrict _ hmem,fun _ _ h => hf (congrArg Subtype.val h)⟩

end Receiver

theorem primeCircle_countable : Countable PrimeCircle.{u} :=
  let _ : Countable RationalCircle :=
    (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ))).countable
  Countable.of_equiv RationalCircle Equiv.ulift.symm

#print axioms primeSlice_derived_le
#print axioms embeds_in_primeSlice
end
end IU.Root.Ch17.JointGroups
