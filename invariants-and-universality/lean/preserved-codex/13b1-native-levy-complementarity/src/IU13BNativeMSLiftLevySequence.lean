import IU13BNativeMSLiftFiniteSequence
import IU13BNativeLevyOrdinalBound

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace IU13B1.Large
variable {M : ZFCModel.{0}} {δ κ : M.obj}

/-- The exact original delta-Levy collapse lifts one actual normal
measure on the higher original measurable together with its entire
finite power sequence. No external countability or ordinal assumption
is imposed on the input model or the two supplied internal cardinals. -/
theorem native_original_levy_finite_measure_sequence
    (hδ : Inaccessible M δ) (dκ : M.mem δ κ) (hκ : Measurable M κ)
    {G : Set M.obj} (g : Generic (levyOrder M δ) G) :
    let A := levyPresentation M δ
    let E := extension A g
    ∃ (U B F C J : M.obj) (U' D H : E.obj),
      Ultra M κ U ∧ NormalMeasure M κ U ∧
      Ultra E (check A g κ) U' ∧ NormalMeasure E (check A g κ) U' ∧
      M.Map F M.omega B ∧ M.Map J M.omega C ∧ E.Map H E.omega D ∧
      (∀ n, M.mem n M.omega →
        SupportStock M n κ (M.app F n) ∧
        FiniteSuccSpec M n U (M.app J n) (M.app F (M.succ n)) (M.app J (M.succ n))) ∧
      ∀ n, E.mem n E.omega →
        SupportStock E n (check A g κ) (E.app (check A g F) n) ∧
        FiniteSuccSpec E n U' (E.app H n) (E.app (check A g F) (E.succ n)) (E.app H (E.succ n)) ∧
        NativeFiniteLiftAt E (check A g F) (check A g J) H n := by
  obtain ⟨U,u,m⟩ := normalize_actual_measure hκ
  obtain ⟨U',B,F,C,J,D,H,u',m',fm,jm,hm,old,new⟩ :=
    native_small_extension_finite_power_sequence (levyPresentation M δ) g u m hκ.1.1 hκ.2.1
      ⟨δ,dκ,levy_carrier_bound hδ⟩
  exact ⟨U,B,F,C,J,U',D,H,u,m,u',m',fm,jm,hm,old,new⟩

end IU13B1.Large
