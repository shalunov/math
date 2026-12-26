import CohenConstructor16410
import SpectrumAdapter

/-! Dispatch the new model constructor's relation names to the published
§16.4.12 adapter. The latter still needs an actual TraceRealization. -/
set_option autoImplicit false
set_option warningAsError true

namespace IU16410
universe u
variable (E : GenericPair.{u}) (g : E.ground.GCH) (p : E.Preserves) (r : E.relationNames)

/-- Trimming arbitrary raw relations to the internal product supplies
the exact shape of the original ordinary-name data. -/
theorem complete_ordinary : OrdinarySubsetNames (E.complete g p r) := by
  let M := E.ground
  intro A y hy
  obtain ⟨a,h⟩ := r A y hy
  obtain ⟨P,hP⟩ := M.poset
  obtain ⟨u,hu⟩ := M.relate A P (M.env a)
    (fun t => M.atPair (t 2) (t 0) (t 1)) (by sets16410)
  refine ⟨u,?_,?_⟩
  · intro z hz
    obtain ⟨x,q,hx,hq,e⟩ := hu.1 _ hz
    exact ⟨x,q,hx,(hP _).mp hq,e⟩
  · intro x hx
    refine (h _ hx).trans ⟨?_,?_⟩
    · rintro ⟨q,hq,t,e⟩
      exact ⟨q,hq,t,(hu.2 x q hx ((hP _).mpr hq)).mpr e⟩
    · rintro ⟨q,hq,t,e⟩
      exact ⟨q,hq,t,(hu.2 x q hx ((hP _).mpr hq)).mp e⟩

/-- No additional ordinary-name hypothesis after completing the pair. -/
noncomputable def complete_spectrum (R : TraceRealization (E.complete g p r)) :
    InvariantsUniversality.CohenSpectrum.CohenExtension
      InvariantsUniversality.OmittedGroup.fixedK.{u} :=
  R.toSpectrum (complete_ordinary E g p r)

theorem complete_spectrum_filter (R : TraceRealization (E.complete g p r)) (q : P.{u}) :
    q ∈ (complete_spectrum E g p r R).forcing.G ↔
      E.extension.mem (E.includeGround (R.elem R.oldP q).val) E.generic := Iff.rfl

end IU16410
