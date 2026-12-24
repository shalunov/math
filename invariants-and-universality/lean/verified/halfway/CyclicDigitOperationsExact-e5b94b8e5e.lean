module
public import CyclicDigitCarrierExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical DirectSum BigOperators LevelDivision.Code
open Set Function MeasureTheory
open Coordinates LevelDivision LevelDivision.Code IU.Root.Ch17.JointGroups
noncomputable section

def cyclicDivMap {X : Type*} {o p : X → ℕ} (h : ∀ i, p i ∣ o i) :
    CyclicSum o →+ CyclicSum p :=
  cyclicAssemble (cyclicGenerator p) (fun i => by
    unfold cyclicGenerator
    rw [← map_nsmul,cyclicNatDivKill (h i),map_zero])

theorem cyclicDivMap_apply {X : Type*} {o p : X → ℕ} (h : ∀ i, p i ∣ o i)
    (c : CyclicSum o) (i : X) :
    cyclicDivMap h c i = cyclicLinear (intCyclicOne (p i))
      (by rw [natCast_zsmul,cyclicNatDivKill (h i)]) (c i) := by
  obtain ⟨a,rfl⟩ := cyclicPack_surjective o c
  change cyclicAssemble (cyclicGenerator p) _ (cyclicPack o a) i = _
  rw [cyclicAssemble_pack]
  change cyclicPack p a i = _
  rw [cyclicPack_apply,cyclicPack_apply,cyclicLinear_of,← intCyclicCoe_as_zsmul]

section BorelOps
variable {X : Type*} [LinearOrder X] [Inhabited X] [MeasurableSpace X] [StandardBorelSpace X]

theorem cyclicDigitAdd_measurable (hX : MeasurableSet {p : X×X | p.1<p.2}) (o : X → ℕ)
    (h : ∀ i, 0 < o i) (ho : Measurable o) :
    Measurable (fun z : cyclicDigits o × cyclicDigits o =>
      digitEquiv o h ((digitEquiv o h).symm z.1 + (digitEquiv o h).symm z.2)) := by
  let m (p : X × ℕ) := p.2 % o p.1
  have hm : Measurable m := (measurable_of_countable (fun x : ℕ×ℕ => x.1 % x.2)).comp
    (measurable_snd.prodMk (ho.comp measurable_fst))
  have hh : Measurable (fun z : cyclicDigits o × cyclicDigits o =>
      indexedDigits m (fun i => Nat.zero_mod (o i)) (z.1.val+z.2.val)) :=
    (indexedDigits_measurable hX m (fun i => Nat.zero_mod _) hm).comp
    ((codedFinsupp_add_measurable hX).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd)))
  suffices hEq : (fun z : cyclicDigits o × cyclicDigits o => (digitEquiv o h ((digitEquiv o h).symm z.1 + (digitEquiv o h).symm z.2)).val) =
      (fun z => indexedDigits m (fun i => Nat.zero_mod (o i)) (z.1.val+z.2.val)) by
    rw [← hEq] at hh
    exact hh.subtype_mk
  funext z
  ext i
  have : NeZero (o i) := ⟨(h i).ne'⟩
  rw [digitEquiv_value,DirectSum.add_apply,map_add,ZMod.val_add,
    indexedDigits_val,Finsupp.add_apply]
  simp only [m,digitEquiv_symm_value,intCyclicZMod_mk,Int.cast_natCast]
  rw [ZMod.val_natCast_of_lt (z.1.property i),ZMod.val_natCast_of_lt (z.2.property i)]

theorem cyclicDigitNeg_measurable (hX : MeasurableSet {p : X×X | p.1<p.2}) (o : X → ℕ)
    (h : ∀ i, 0 < o i) (ho : Measurable o) :
    Measurable (fun z : cyclicDigits o => digitEquiv o h (-(digitEquiv o h).symm z)) := by
  let m (p : X × ℕ) := (o p.1-p.2) % o p.1
  have hm : Measurable m := (measurable_of_countable (fun x : ℕ×ℕ => (x.1-x.2) % x.1)).comp
    ((ho.comp measurable_fst).prodMk measurable_snd)
  have h0 (i : X) : m (i,0) = 0 := by simp [m]
  have hh : Measurable (fun z : cyclicDigits o => indexedDigits m h0 z.val) :=
    (indexedDigits_measurable hX m h0 hm).comp measurable_subtype_coe
  suffices hEq : (fun z : cyclicDigits o => (digitEquiv o h (-(digitEquiv o h).symm z)).val) =
      (fun z => indexedDigits m h0 z.val) by
    rw [← hEq] at hh
    exact hh.subtype_mk
  funext z
  ext i
  have : NeZero (o i) := ⟨(h i).ne'⟩
  rw [digitEquiv_value,DFinsupp.neg_apply,map_neg,ZMod.neg_val',indexedDigits_val]
  simp only [m,digitEquiv_symm_value,intCyclicZMod_mk,Int.cast_natCast]
  rw [ZMod.val_natCast_of_lt (z.property i)]

theorem cyclicDigitReduction_measurable (hX : MeasurableSet {p : X×X | p.1<p.2})
    {o p : X → ℕ} (hn : ∀ i, 0 < o i) (hm : ∀ i, 0 < p i) (hp : Measurable p)
    (h : ∀ i, p i ∣ o i) :
    Measurable (fun z : cyclicDigits o => digitEquiv p hm (cyclicDivMap h ((digitEquiv o hn).symm z))) := by
  let M (t : X × ℕ) := t.2 % p t.1
  have hM : Measurable M := (measurable_of_countable (fun x : ℕ×ℕ => x.1 % x.2)).comp
    (measurable_snd.prodMk (hp.comp measurable_fst))
  have hh : Measurable (fun z : cyclicDigits o => indexedDigits M (fun i => Nat.zero_mod (p i)) z.val) :=
    (indexedDigits_measurable hX M (fun i => Nat.zero_mod _) hM).comp measurable_subtype_coe
  suffices hEq : (fun z : cyclicDigits o => (digitEquiv p hm (cyclicDivMap h ((digitEquiv o hn).symm z))).val) =
      (fun z => indexedDigits M (fun i => Nat.zero_mod (p i)) z.val) by
    rw [← hEq] at hh
    exact hh.subtype_mk
  funext z
  ext i
  rw [digitEquiv_value,cyclicDivMap_apply,digitEquiv_symm_value,cyclicLinear_of,
    ← intCyclicCoe_as_zsmul,intCyclicZMod_mk,Int.cast_natCast,ZMod.val_natCast,indexedDigits_val]

end BorelOps

end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.cyclicDigitReduction_measurable
