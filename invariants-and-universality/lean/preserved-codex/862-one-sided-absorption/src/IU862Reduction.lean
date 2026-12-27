import IU862Escape
import IU862PushBank

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

/-- For each bank of internal maps there is an exact obstruction to
the ordered absorption construction with actual representing rows. -/
theorem ordered_absorption_iff {L F : M.obj} (ad : AD M)
    (l : Ultra M (Deg M) L) (m : Martin M L) (f : WitnessBank M F) :
    (∀ n : N M, ¬ ClosedEscape M (read M F n.v)) ↔
    ∃ W laws, GenuineRepresentingRows M laws W ∧
      (∀ n : N M, Pushes M (Deg M) L (Deg M) (read M W n.v) (read M F n.v)) ∧
      Strict M (Deg M) L (Arrays M M.omega) (ActualDegreeFull M laws) ∧
      Maps M (Deg M) (Arrays M M.omega) (FullOutcomeGraph M F) ∧
      Pushes M (Deg M) L (Arrays M M.omega) (ActualDegreeFull M laws) (FullOutcomeGraph M F) ∧
      ∀ laws', GenuineRepresentingRows M laws' W → ActualDegreeFull M laws = ActualDegreeFull M laws' := by
  have g (n : N M) := (mapSpace_spec _ _ _).mp (f.2 _ n.ok)
  constructor
  · intro no
    obtain ⟨W,w,u,p,_⟩ := image_roster l f
    have r (n : N M) : ∃ μ, BorelProbability M μ ∧
        RowRepresentsDegreeLaw M μ (read M W n.v) :=
      byContradiction (fun h => no n ((closed_escape_iff ad l m (u n) (g n) (p n)).mpr h))
    obtain ⟨laws,rr,s,b,h,v⟩ := countable_strict ad l m f w u p r
    exact ⟨W,laws,rr,p,s,b,h,v⟩
  · rintro ⟨W,laws,r,p,_⟩ n hn
    obtain ⟨prob,w,v⟩ := r.2.2 n
    exact (closed_escape_iff ad l m w (g n) (p n)).mp hn ⟨_,prob,v⟩

/-- Binary and countable conclusions for all the original witnesses,
including existence of a representing probability roster in the countable
clause. Repetition of any witness recovers the necessary compact test.
This is a reduction of the remaining proof, not an exclusion of escape. -/
theorem absorption_reduction {L : M.obj} (ad : AD M)
    (l : Ultra M (Deg M) L) (m : Martin M L) :
    ¬ PredecessorEscape M L ↔
    (∀ W, Ultra M (Deg M) W →
      (∃ T, TensorLaw M (Deg M) (Deg M) W L T) ∧
      ∀ T, TensorLaw M (Deg M) (Deg M) W L T →
      (Strict M (Deg M) L (Deg M) W ↔
      Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
      Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T)) ∧
    (∀ F, WitnessBank M F → (∀ n : N M, ∃ U, Strict M (Deg M) L (Deg M) U ∧
        Pushes M (Deg M) L (Deg M) U (read M F n.v)) →
      ∃ W laws, GenuineRepresentingRows M laws W ∧
      (∀ n : N M, Pushes M (Deg M) L (Deg M) (read M W n.v) (read M F n.v)) ∧
      Strict M (Deg M) L (Arrays M M.omega) (ActualDegreeFull M laws) ∧
      Maps M (Deg M) (Arrays M M.omega) (FullOutcomeGraph M F) ∧
      Pushes M (Deg M) L (Arrays M M.omega) (ActualDegreeFull M laws) (FullOutcomeGraph M F) ∧
      ∀ laws', GenuineRepresentingRows M laws' W → ActualDegreeFull M laws = ActualDegreeFull M laws') := by
  constructor
  · intro no
    have represent := (no_escape_iff ad l m).mp no
    constructor
    · intro W w
      refine ⟨tensor_exists w l,fun T t => absorption_iff_of_sections ad l m w t ?_⟩
      intro s
      obtain ⟨μ,p,r⟩ := represent W s
      exact uniform_sections_of_representation ad l m p r
    · intro F f s
      apply (ordered_absorption_iff ad l m f).mp
      intro n hn
      obtain ⟨U,u,p⟩ := s n
      exact (closed_escape_iff ad l m u.1 ((mapSpace_spec _ _ _).mp (f.2 _ n.ok)) p).mp hn
        (represent U u)
  · rintro ⟨_,all⟩ ⟨W,f,s,_,g,p,_,h⟩
    have a : WitnessBank M (repeatGraph M f) :=
      repeatGraph_maps ((mapSpace_spec _ _ _).mpr g)
    have t := all _ a (fun n => ⟨W,s,by rw [repeatGraph_read]; exact p⟩)
    have k := (ordered_absorption_iff ad l m a).mpr t 0
    rw [repeatGraph_read] at k
    exact k h

/-- Single-model crosswalk for the four printed clauses. The reverse tensor
and all translated fair equivalences hold outright. The last equivalence
isolates precisely the unresolved general step for the representing-law route. -/
theorem one_sided_absorption_scope (M : Model.{u}) (ad : AD M) :
    ∃ L, Ultra M (Deg M) L ∧ Martin M L ∧
      (∀ Y V, Ultra M Y V → (∀ x, ¬ M.mem (M.pair x x) V) →
        ∃ T, TensorLaw M (Deg M) Y L V T ∧ Strict M (ProdObj M (Deg M) Y) T (Deg M) L) ∧
      (∃ μ, NativeFair M μ ∧ (∀ ρ, NativeFair M ρ → ρ = μ) ∧
        Maps M (Deg M) (M.power (M.power (Deg M))) (shiftFamily M μ) ∧
        ∀ d, M.mem d (Deg M) → let W := read M (shiftFamily M μ) d
          (∀ a : Real M, degree a = d → W = shiftedLaw a μ) ∧
          Ultra M (Deg M) W ∧
          (∃ T, TensorLaw M (Deg M) (Deg M) W L T) ∧
          (∃ ν, BorelProbability M ν ∧ RowRepresentsDegreeLaw M ν W) ∧
          ∀ T ν, TensorLaw M (Deg M) (Deg M) W L T → BorelProbability M ν →
            RowRepresentsDegreeLaw M ν W →
            Ultra M (Arrays M M.omega) (powerLaw M ν) ∧
            (Projects M (Deg M) L (Deg M) W ↔
              Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
              Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T) ∧
            ((Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
              Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T) ↔
              Projects M (Deg M) L (Arrays M M.omega) (powerLaw M ν))) ∧
      (¬ PredecessorEscape M L ↔
      (∀ W, Ultra M (Deg M) W →
        (∃ T, TensorLaw M (Deg M) (Deg M) W L T) ∧
        ∀ T, TensorLaw M (Deg M) (Deg M) W L T →
        (Strict M (Deg M) L (Deg M) W ↔
        Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
        Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T)) ∧
      (∀ F, WitnessBank M F → (∀ n : N M, ∃ U, Strict M (Deg M) L (Deg M) U ∧
          Pushes M (Deg M) L (Deg M) U (read M F n.v)) →
        ∃ W laws, GenuineRepresentingRows M laws W ∧
        (∀ n : N M, Pushes M (Deg M) L (Deg M) (read M W n.v) (read M F n.v)) ∧
        Strict M (Deg M) L (Arrays M M.omega) (ActualDegreeFull M laws) ∧
        Maps M (Deg M) (Arrays M M.omega) (FullOutcomeGraph M F) ∧
        Pushes M (Deg M) L (Arrays M M.omega) (ActualDegreeFull M laws) (FullOutcomeGraph M F) ∧
        ∀ laws', GenuineRepresentingRows M laws' W → ActualDegreeFull M laws = ActualDegreeFull M laws')) := by
  obtain ⟨L,l,m,rev⟩ := printed_reverse_strict_of_ad ad
  exact ⟨L,l,m,rev,translated_equivalences ad l m,absorption_reduction ad l m⟩

end IU862.Native.Bridge
end
