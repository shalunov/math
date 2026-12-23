module
public import RelationalPackingExact
public import RelationalLargestExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Packing
open IU.Root
noncomputable section

theorem relationBank_card {I : Type u} {r : ℕ} {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (hI : Finite I ∨ (Countable I ∧ b ^ ℵ₀ = b)) :
    Cardinal.mk (relationBank (I:=I) (r:=r) (b:=b)) ≤ b := by
  have hBase := slot_card_power hb r
  rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id]
  apply (Cardinal.power_le_power_right hBase).trans
  rcases hI with hfin|⟨hct,hpow⟩
  · let : Finite I := hfin
    let : Fintype I := Fintype.ofFinite I
    rw [Cardinal.mk_fintype]
    exact Cardinal.power_nat_le hb
  · let : Countable I := hct
    exact (Cardinal.power_le_power_left (Cardinal.aleph0_pos.trans_le hb).ne'
      Cardinal.mk_le_aleph0).trans_eq hpow

/-- Unrestricted relations, Proposition 15.5.1 (uni:rel), in its
literal bounded-cardinality form for finite or countable signatures. -/
theorem unrestricted_relations {I : Type u} (ar : I → ℕ) {r : ℕ} (hr : 2 ≤ r) (hp : ∀ i, 0 < ar i)
    (har : ∀ i, ar i ≤ r) (hj : ∃ j, ar j = r)
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (hI : Finite I ∨ (Countable I ∧ b ^ ℵ₀ = b)) :
    RelNumber ar a b = ArrayNumber r a b Bitslot.{u} := by
  obtain ⟨j,hj⟩ := hj
  let k : Fin r := ⟨0,by omega⟩
  let : Nonempty I := ⟨j⟩
  let : Countable I := hI.elim (fun h => @Finite.to_countable _ h) And.left
  have hi : Cardinal.mk I ≤ a := Cardinal.mk_le_aleph0.trans ha
  have hbank := relationBank_card (I:=I) (r:=r) (ha.trans hab) hI
  apply congrArg sInf
  apply Set.ext
  intro q
  exact (relCover_iff_full ar a b q).trans
    ⟨relational_full_lower j hj ha q,relational_full_upper k hp har ha hab hi hbank q⟩

#print axioms unrestricted_relations
end
end IU.Root.Packing
