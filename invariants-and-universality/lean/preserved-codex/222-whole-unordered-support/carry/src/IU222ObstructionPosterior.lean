import IU222AcceptedLaw
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {G : M.obj} {T : N M → Real M → N M} {x C E : Real M}
  {k n : N M} {f : Fn M} {P : Real M → Prop} {X Y Z : Real M → Real M}

structure Readout (P : Real M → Prop) (X Y Z : Real M → Real M) : Prop where
  data : ChangeData P X Y Z
  digits : CodedReadings P X Y (digitTest X)
  other : CodedReadings P X Z (digitTest X)
  common : CodedReadings P X (Together Y Z) (digitTest X)
  forward : CodedReadings P X Y (Indexed Y Z)
  backward : CodedReadings P X Z (Indexed Z Y)
  jointLeft : CodedReadings P X Y (BothTests (Indexed Y Z) (digitTest X))
  jointRight : CodedReadings P X Z (BothTests (Indexed Z Y) (digitTest X))
  law : AE M (PosteriorEnergy P X Y Z)

theorem readout (ad : AD M) (h : ChangeData P X Y Z) : Readout P X Y Z where
  data := h
  digits := coded_readings h.domain h.input h.left (digitTests h.input)
  other := coded_readings h.domain h.input h.right (digitTests h.input)
  common := coded_readings h.domain h.input (fun r => (h.left r).join (h.right r))
    (digitTests h.input)
  forward := coded_readings h.domain h.input h.left (indexTests h)
  backward := coded_readings h.domain h.input h.right (indexTests h.swap)
  jointLeft := coded_readings h.domain h.input h.left (bothTestsD (indexTests h) (digitTests h.input))
  jointRight := coded_readings h.domain h.input h.right (bothTestsD (indexTests h.swap) (digitTests h.input))
  law := posterior_energy ad h

/-- The tag function is any actual internal numerical family. In
particular this applies to a packing of three numerical slots. It
does not construct invariant component labels. -/
theorem obstruction_posterior (ad : AD M) (o : Obstruction x n G C E) :
    ∃ k f, Chart k f ∧ n ≤ pow k ∧ ¬Vanishes (Domain k f n E) ∧
    (∀ m, units (Domain k f n E) (plus k m) ≤ stretch n m ∧
      stretch n m ≤ S (units (Domain k f n E) (plus k m))) ∧
    (∀ a P, Region M P →
      Adjacent (units (fun r => Domain k f n E r ∧ P (lifted k f G n a r)))
        (units (fun r => Domain k f n E r ∧ P r))) ∧
    ∀ T, Indices M T →
      (∀ a, Readout (Domain k f n E) (residual k) (observe k f (received G T))
        (observe k f (shifted G n a T)) ∧
        ∀ r, Domain k f n E r → observe k f (shifted G n a T) r =
          observe k f (received G T) (lifted k f G n a r)) ∧
      (¬Eventual G n → ∀ b d, 0 < d → ¬Vanishes (MissedBlocks k f G E n T b d)) := by
  obtain ⟨k,l,f,h⟩ := chart_exists n
  exact ⟨k,f,h,l,domain_positive ad o h l,domain_normalizer ad h l (safe_code ad o.small).1,
    fun a _ p => lifted_law ad o h l p a,fun T t =>
      ⟨fun a => ⟨readout ad (tagged_change o h t a),observed_lift o h l T a⟩,
        fun z b _ d => missed_positive ad h l t d z E b (safe_code ad o.small).1⟩⟩

end IU222FO.Decode
