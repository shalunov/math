import IUGregoryActualGenericBorelHostPins
import IUGregoryActualBorelReadBank

universe x y u v

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {B : Type u} {Q : Type v} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra Q]

/-- Ordinary Borel reductions preserve pinning downward, preserving
the original source and host codings. The returned pin is a genuine
point of the source, not only an element of the target class. -/
theorem HostBooleanPinnedOn.pull_reduction [Nontrivial B] {X : Type x} {Y : Type y}
    [MeasurableSpace X] [MeasurableSpace Y]
    (C : HostBorelCoding X) (D : HostBorelCoding Y)
    (P : IndependentBooleanProduct B B Q) (E : Setoid X) (F : Setoid Y)
    (mE : MeasurableSet {p : X×X | E.r p.1 p.2}) (mF : MeasurableSet {p : Y×Y | F.r p.1 p.2})
    {H : Set X} (hH : MeasurableSet H) (hpin : HostBooleanPinnedOn C P E.r H)
    (f : Y→X) (mf : Measurable f) (incl : ∀ y,f y∈H)
    (red : ∀ y z,F.r y z↔E.r (f y) (f z)) :
    HostBooleanPinnedOn D P F.r univ := by
  intro V hD hCoh
  let mapPoint (z : ValueList) := C.code (f (D.back z))
  have mrec : Measurable mapPoint := C.embedding.measurable.comp (mf.comp D.backBorel)
  obtain ⟨G,hG⟩:=exists_BorelReadBank mrec
  let W := G.onName V
  have bH : ForcesBorel W (C.code '' H) := by
    have bpre : ForcesBorel V (G.read⁻¹' (C.code '' H)) := by
      apply hD.monotone (G.measurable_read (C.code_image_borel hH))
      intro q _
      change G.read q∈C.code '' H
      rw [hG]
      exact ⟨f (D.back q),incl _,rfl⟩
    exact ((G.forces_iff V (C.code_image_borel hH)).mpr bpre)
  let S : Set ValueList := {z | E.r (C.back (evenRead z)) (C.back (oddRead z))}
  have mS : MeasurableSet S := mE.preimage
    ((C.backBorel.comp measurable_evenRead).prodMk (C.backBorel.comp measurable_oddRead))
  have coh : ForcesBorel (pairedName P W W) S := by
    rw [←G.paired_value G P V V]
    apply ((G.paired G).forces_iff (pairedName P V V) mS).mpr
    have eq : (G.paired G).read⁻¹' S={z | F.r (D.back (evenRead z)) (D.back (oddRead z))} := by
      ext z
      change E.r (C.back (((G.paired G).read z)∘fun i=>2*i))
          (C.back (((G.paired G).read z)∘fun i=>2*i+1)) ↔ _
      rw [G.paired_read_even,G.paired_read_odd,hG]
      change E.r (C.back (C.code (f (D.back (evenRead z))))) (C.back (C.code (f (D.back (oddRead z)))))↔_
      rw [C.back_code,C.back_code]
      exact (red _ _).symm
    rw [eq]
    exact hCoh
  obtain ⟨p,_pH,hp⟩:=hpin W bH coh
  let T : Set ValueList := {z | E.r (C.back z) p}
  have mT : MeasurableSet T := mE.preimage (C.backBorel.prodMk measurable_const)
  have port := (G.forces_iff V mT).mp hp
  obtain ⟨z,hz⟩:=port.pointExists
  let y := D.back z
  have zp : E.r (f y) p := by
    change E.r (C.back (G.read z)) p at hz
    rw [hG] at hz
    change E.r (C.back (C.code (f y))) p at hz
    rwa [C.back_code (f y)] at hz
  refine ⟨y,mem_univ _,port.monotone (mF.preimage (D.backBorel.prodMk measurable_const)) ?_⟩
  intro q hq
  change E.r (C.back (G.read q)) p at hq
  rw [hG] at hq
  change E.r (C.back (C.code (f (D.back q)))) p at hq
  rw [C.back_code (f (D.back q))] at hq
  exact (red _ _).mpr (E.trans hq (E.symm zp))

end
end InvariantsUniversality.HomogeneousHost
#print axioms InvariantsUniversality.HomogeneousHost.HostBooleanPinnedOn.pull_reduction
