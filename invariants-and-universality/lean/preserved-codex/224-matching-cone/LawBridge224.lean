import SingleTape224
import OrbitJoin224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}

/-- The remaining independent field of FairFacts. -/
def ZeroOne (M : Model.{u}) := ∀ {I}, CountableIn M I → ∀ P, D (base M) P →
  (∀ r t, IU222FO.Rows M I r → IU222FO.Rows M I t → FlipPair M I r t → (P r ↔ P t)) →
  Typical M I P ∨ Null M I P

theorem fair (ad : AD M) (z : ZeroOne M) : FairFacts M :=
  ⟨sections_of_ad M ad,full_product,simultaneous_of_ad ad,z⟩

theorem sample_rows_eq (n : IU224.Numbering M I e) (x : Real M) :
    IU221FO.sample I e x = IU224.rows M I (IU224.layout M I e) x.v := by
  have hr := raw.mpr (IU224.rows_maps I (IU224.layout M I e) x.v)
  apply rows_eq (sample_rows _ _ _) hr
  intro i hi
  rw [sample_at hi]
  apply Real.by_mem
  intro k
  rw [← array_read hr hi,IU224.physical_bit n hi]
  rw [← bit_one,← bit_one,stripe_bit]; rfl

theorem numberedAE (ad : AD M) (n : IU224.Numbering M I e) (B : M.obj) :
    Typical M I (fun r => M.mem r B) ↔
      IU863.AE (fun x : Real M => M.mem (IU224.rows M I (IU224.layout M I e) x.v) B) := by
  simp only [← sample_rows_eq n]
  exact (sample_null ad (I:=I) (e:=e) ⟨n.1.1,n.2⟩ (P:=fun r => ¬M.mem r B)
    (fun v => ((sampleD v I e).mem (V.const B)).neg)).trans (thin_ae _)

theorem law_eq (ad : AD M) (z : ZeroOne M) (c : CountableIn M I)
    (l : IU224.Layout M I e) (G a : M.obj) :
    law M I G a = IU224.dist M I G a e := by
  apply M.ext
  intro E
  rw [layoutOrbit (fair ad z) c l M.empty,IU224.dist_mem]
  exact and_congr_right fun _ => singleTape ad M.empty
    (P:=fun x => M.mem (IU224.sample M I G a (IU224.rows M I e x.v)) E)
    (fun v => (IU224.orbitV I G (IU224.drawV I a (IU224.rowsV I e v.v))).mem (V.const E))

theorem transport_iff (ad : AD M) (z : ZeroOne M)
    (ci : CountableIn M I) (cj : CountableIn M J) (li : IU224.Layout M I e)
    (lj : IU224.Layout M J d) :
    Transport M I G a J H b T U f ↔ IU224.Exact M I G a e J H b d T U f := by
  rw [Transport,law_eq ad z ci li,law_eq ad z cj lj]; rfl

end Joined224
