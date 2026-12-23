module
public import KunenBorelRectanglesExact

@[expose] public section
namespace InvariantsUniversality.KunenBorel
open scoped Classical Ordinal Cardinal
open InvariantsUniversality.LevelDivision.Code
noncomputable section

def natTag (n : ℕ) : Cantor := fun k => decide (k=n)

theorem natTag_injective : Function.Injective natTag := by
  intro n m h
  have he := congrFun h n
  simpa [natTag] using he

def countableTest : Set (Cantor×Cantor) := {z | ∃ n : ℕ, z.2 = natTag n ∧ z.1 n = true}

theorem countableTest_measurable : MeasurableSet countableTest := by
  apply measurable_exists
  intro n
  exact (measurable_snd (measurableSet_singleton (natTag n))).inter
    (show MeasurableSet ((fun z : Cantor×Cantor => z.1 n) ⁻¹' {true}) from
      ((measurable_pi_apply n).comp measurable_fst) (measurableSet_singleton true))

theorem countableTest_universal (A : Type) [Countable A] : Decoder A countableTest := by
  obtain ⟨e⟩ := (countable_iff_nonempty_embedding (α:=A)).mp inferInstance
  intro S
  refine ⟨fun x n => decide (∃ y : A, e y = n ∧ (x,y) ∈ S),fun y => natTag (e y),fun x y => ?_⟩
  change (∃ n : ℕ, natTag (e y) = natTag n ∧ decide (∃ t : A, e t = n ∧ (x,t) ∈ S) = true) ↔ _
  constructor
  · rintro ⟨n,hn,hy⟩
    obtain ⟨t,ht,hs⟩ := of_decide_eq_true hy
    exact (e.injective (ht.trans (natTag_injective hn).symm)) ▸ hs
  · intro h
    exact ⟨e y,rfl,decide_eq_true ⟨y,rfl,h⟩⟩

abbrev CountableRank := Set.Iio (Ordinal.omega 1 : Ordinal.{0})

theorem countableRank_cardinal : Cardinal.mk CountableRank = Cardinal.lift.{1,0} (ℵ₁ : Cardinal.{0}) := by
  rw [Cardinal.mk_Iio_ordinal,Ordinal.card_omega]

theorem catalog_diagonal (A : Type) (hu : ¬Countable A) (hK : Kunen A) :
    ∃ a : CountableRank, Decoder A (catalog a) := by
  by_contra h
  have hh (a : CountableRank) : ∃ S, ¬Represent (catalog a) (S : Set (A×A)) :=
    not_forall.mp (fun hD => h ⟨a,hD⟩)
  choose bad hbad using hh
  have hc : (ℵ₁ : Cardinal.{0}) ≤ Cardinal.mk A := by
    rw [Cardinal.aleph_one_le_iff,Cardinal.aleph0_lt_mk_iff]
    exact ⟨hu⟩
  have hω : ℵ₀ ≤ Cardinal.mk A := (Cardinal.aleph0_lt_mk_iff.mpr (show Uncountable A from ⟨hu⟩)).le
  have hprod : Cardinal.mk (CountableRank×A) ≤ Cardinal.lift.{1,0} (Cardinal.mk A) := by
    rw [Cardinal.mk_prod]
    simp only [Cardinal.lift_id',countableRank_cardinal,← Cardinal.lift_mul]
    exact Cardinal.lift_le.mpr ((mul_le_mul' hc (le_refl (Cardinal.mk A))).trans_eq (Cardinal.mul_eq_self hω))
  obtain ⟨slot⟩ := (Cardinal.lift_mk_le' (α:=CountableRank×A) (β:=A)).mp
    (by simpa only [Cardinal.lift_id'] using hprod)
  let S : Set (A × A) := {p | ∃ a x y, (x,y) ∈ bad a ∧ slot (a,x) = p.1 ∧ slot (a,y) = p.2}
  obtain ⟨a,p,q,hpq⟩ := each_expression_catalog hK S
  apply hbad a
  refine ⟨fun x => p (slot (a,x)), fun y => q (slot (a,y)),fun x y => (hpq _ _).trans ?_⟩
  constructor
  · rintro ⟨b,u,v,hb,hu,hv⟩
    have e := slot.injective hu
    have e' := slot.injective hv
    have hb₁ : b = a := congrArg Prod.fst e
    have hu₁ : u = x := congrArg Prod.snd e
    have hv₁ : v = y := congrArg Prod.snd e'
    rwa [hb₁,hu₁,hv₁] at hb
  · exact fun h => ⟨a,x,y,h,rfl,rfl⟩

theorem kunen_single_decoder (A : Type) (hK : Kunen A) :
    ∃ R : Set (Cantor×Cantor), MeasurableSet R ∧ Decoder A R := by
  by_cases h : Countable A
  · exact ⟨countableTest,countableTest_measurable,countableTest_universal A⟩
  · obtain ⟨a,ha⟩ := catalog_diagonal A h hK
    exact ⟨catalog a,catalog_measurable a,ha⟩

end
end InvariantsUniversality.KunenBorel
#print axioms InvariantsUniversality.KunenBorel.kunen_single_decoder
