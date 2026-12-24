module
public import TorsionValueEmbeddingExact
public import LevelDivisionBorelFiniteSumExact
public import SuccessiveRootsExtendHomExact
public import Mathlib.SetTheory.Cardinal.Finsupp

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical BigOperators Cardinal LevelDivision.Code LevelDivision
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots LevelDivision LevelDivision.Code
open IU.Root.Ch17.JointGroups
noncomputable section

abbrev FixedAmbient := AmbientDivisible CantorLex

theorem fixedAmbient_divisible : DivisibleAbelian FixedAmbient := by
  apply finitelySupported_divisible
  intro n hn x
  obtain ⟨q,hq⟩ := circle_divisible n hn x.2
  refine ⟨(x.1 / n,q),Prod.ext ?_ hq⟩
  change n • (x.1 / n) = x.1
  rw [← Nat.cast_smul_eq_nsmul ℚ,smul_eq_mul]
  field_simp [show (n:ℚ)≠0 from Nat.cast_ne_zero.mpr hn.ne']

theorem fixedAmbient_standardBorel : StandardBorelSpace FixedAmbient :=
  codedFinsupp_standardBorel cantorLex_measurable_lt

theorem fixedAmbient_add : Measurable (fun z : FixedAmbient×FixedAmbient => z.1+z.2) :=
  codedFinsupp_add_measurable cantorLex_measurable_lt

theorem fixedAmbient_neg : Measurable (fun x : FixedAmbient => -x) := by
  simpa only [Function.comp_def,id_eq,neg_one_zsmul] using (codedFinsupp_zsmul_measurable (C:=ℚ×RationalCircle)
    cantorLex_measurable_lt).comp ((measurable_const : Measurable (fun _ : FixedAmbient => (-1:ℤ))).prodMk measurable_id)

theorem fixedAmbient_zsmul : Measurable (fun z : ℤ×FixedAmbient => z.1 • z.2) :=
  codedFinsupp_zsmul_measurable cantorLex_measurable_lt

theorem fixedAmbient_embedding (A : Type) [AddCommGroup A] (hA : #A ≤ Cardinal.continuum) :
    ∃ a : A →+ FixedAmbient, Injective a := by
  obtain ⟨e,he⟩ := embeds_small_divisible A hA
  obtain ⟨f⟩ := Cardinal.eq.mp ((Cardinal.mk_ord_toType Cardinal.continuum).trans cantorLex_card.symm)
  let p : ULift RationalDivisibleAtom ≃+ ℚ×RationalCircle :=
    { Equiv.ulift with map_add' := fun _ _ => rfl }
  let E : SmallDivisible Cardinal.continuum →+ FixedAmbient :=
    (Finsupp.mapDomain.addMonoidHom f).comp (Finsupp.mapRange.addMonoidHom p.toAddMonoidHom)
  refine ⟨E.comp e,?_⟩
  change Injective (fun x => Finsupp.mapDomain f ((Finsupp.mapRange.addMonoidHom p.toAddMonoidHom) (e x)))
  exact (Finsupp.mapDomain_injective f.injective).comp
    ((Finsupp.mapRange_injective p.toAddMonoidHom (map_zero _) p.injective).comp he)

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.fixedAmbient_embedding
