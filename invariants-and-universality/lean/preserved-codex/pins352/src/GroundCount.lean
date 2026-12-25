import Counting

open Set Filter Function Cardinal
open scoped Classical
namespace Pins
noncomputable section
universe u x
variable {X : Type x} [MeasurableSpace X] {F : Setoid X}

/-- Ground points are presented by constant names on the one-point forcing. -/
def groundName (F : Setoid X) (p : X) : Virtual.{u,x} F where
  P := ULift.{u} Unit
  t := fun _ => p
  name := Name.const p
  stable := Eventually.of_forall fun _ => F.refl p

/-- Distinct ground classes remain distinct in every catalogue. -/
theorem Catalogue.ground_injection (c : Catalogue.{u,x} F)
    (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) : Nonempty (Quotient F ↪ c.I) := by
  choose f hf using fun i : Quotient F => c.total (groundName F i.out)
  refine ⟨⟨f,?_⟩⟩
  intro i j h
  have hi := hf i
  rw [h] at hi
  have e := virtual_trans mF hi (hf j).flip
  obtain ⟨_,eq⟩ := e.exists
  exact Quotient.out_equiv_out.mp eq

theorem infinite_virtual [StandardBorelSpace X]
    (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) (h : Infinite (Quotient F)) :
    ℵ₀ ≤ vCard.{u,x} F := by
  obtain ⟨c⟩ := has_catalogue.{u,x} mF
  obtain ⟨f⟩ := c.ground_injection mF
  let _ : Infinite c.I := Infinite.of_injective f f.injective
  rw [c.v_eq mF]
  exact aleph0_le_mk _

theorem uncountable_virtual [StandardBorelSpace X]
    (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) (h : Uncountable (Quotient F)) :
    ℵ₀ < vCard.{u,x} F := by
  obtain ⟨c⟩ := has_catalogue.{u,x} mF
  obtain ⟨f⟩ := c.ground_injection mF
  rw [c.v_eq mF]
  exact aleph0_lt_mk_iff.mpr f.injective.uncountable

/-- Stability decides the truth value of every bit. The resulting decisions
are realized by one ground sequence. -/
theorem equality_pinned :
    Pinned.{u,0} (Setoid.ker (id : (ℕ → Bool) → (ℕ → Bool))) := by
  intro P _ _ t ht h
  have each (i : ℕ) : ∃ b : Prop, ∀ᶠ z in gen P, t z i = true ↔ b := by
    have nice : Nice (fun z => t z i = true) :=
      (ht.comp (measurable_pi_apply i)) _ (measurableSet_singleton true)
    apply nice.ground
    filter_upwards [h] with z hz
    change t z.fst = t z.snd at hz
    rw [hz]
    exact id
  choose b hb using each
  have all := eventually_countable_forall.mpr hb
  obtain ⟨w,hw⟩ := all.exists
  refine ⟨t w,?_⟩
  filter_upwards [all] with z hz
  change t z = t w
  funext i
  exact Bool.eq_iff_iff.mpr ((hz i).trans (hw i).symm)

theorem equality_virtual :
    vCard.{u,0} (Setoid.ker (id : (ℕ → Bool) → (ℕ → Bool))) = 2 ^ (ℵ₀ : Cardinal.{u}) := by
  let E := Setoid.ker (id : (ℕ → Bool) → (ℕ → Bool))
  have mE : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | E.r p.1 p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  let I := ULift.{u} (ℕ → Bool)
  let rep : I → Virtual.{u,0} E := fun i => groundName E i.down
  have sep (i j : I) (h : Eqv E (rep i).t (rep j).t) : i = j := by
    obtain ⟨_,eq⟩ := h.exists
    exact ULift.ext eq
  have total (a : Virtual.{u,0} E) : ∃ i, Eqv E a.t (rep i).t := by
    obtain ⟨x,hx⟩ := equality_pinned a.P a.t a.name a.stable
    exact ⟨ULift.up x,gen_fst.eventually hx⟩
  let c : Catalogue.{u,0} E := ⟨I,rep,sep,total⟩
  rw [c.v_eq mE]
  change #(ULift.{u} (ℕ → Bool)) = _
  simp only [mk_uLift,mk_arrow,mk_bool,mk_nat,lift_uzero,lift_power,lift_ofNat,lift_aleph0]

end
end Pins
#print axioms Pins.infinite_virtual
#print axioms Pins.uncountable_virtual
#print axioms Pins.equality_pinned
#print axioms Pins.equality_virtual
