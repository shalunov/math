import IU862FinitePrefixes
import IU881MartinOuter

/-! §8.6.2, One-sided absorption. Both imports use the same arbitrary
membership structure. The only hypothesis is internal determinacy. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862
open IU862.Native IU862.Native.Arithmetic IU862.Native.Iteration
open IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
set_option maxHeartbeats 5400000
set_option maxRecDepth 7200

/-- The native Martin law is unique. For its images, strictness is equivalent
to actual probability representation. The binary, translated, finite and
countable conclusions all refer to this law and quantify over internal maps. -/
theorem printed_one_sided_absorption_8_6_2 (M : Model.{u}) (ad : AD M) :
    ∃ L, Ultra M (Deg M) L ∧ Martin M L ∧
      (∀ K, Ultra M (Deg M) K → Martin M K → K = L) ∧
      (∀ W, Ultra M (Deg M) W →
        (Strict M (Deg M) L (Deg M) W ↔
          Projects M (Deg M) L (Deg M) W ∧
          ∃ μ, BorelProbability M μ ∧ RowRepresentsDegreeLaw M μ W)) ∧
      (∀ f, Maps M (Deg M) (Deg M) f →
        Ultra M (Deg M) (ImageLaw M L f) ∧
        Pushes M (Deg M) L (Deg M) (ImageLaw M L f) f ∧
        (Strict M (Deg M) L (Deg M) (ImageLaw M L f) ↔
          ∃ μ, BorelProbability M μ ∧ RowRepresentsDegreeLaw M μ (ImageLaw M L f))) ∧
      (∀ W f T, Strict M (Deg M) L (Deg M) W →
        Maps M (Deg M) (Deg M) f → Pushes M (Deg M) L (Deg M) W f →
        TensorLaw M (Deg M) (Deg M) W L T →
        ∃ g, Maps M (Deg M) (ProdObj M (Deg M) (Deg M)) g ∧
          (∀ d, M.mem d (Deg M) →
            read M g d = M.ordered (read M f d) (JoinDegree M d (read M f d))) ∧
          Pushes M (Deg M) L (ProdObj M (Deg M) (Deg M)) T g) ∧
      (∀ Y V, Ultra M Y V → (∀ x, ¬ M.mem (M.pair x x) V) →
        (∃ T, TensorLaw M (Deg M) Y L V T) ∧
        ∀ T, TensorLaw M (Deg M) Y L V T →
          Strict M (ProdObj M (Deg M) Y) T (Deg M) L) ∧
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
      (∀ W, Ultra M (Deg M) W →
        (∃ T, TensorLaw M (Deg M) (Deg M) W L T) ∧
        ∀ T, TensorLaw M (Deg M) (Deg M) W L T →
        (Strict M (Deg M) L (Deg M) W ↔
        Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
        Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T)) ∧
      (∀ n : N M, ∀ F, Maps M n.v (MapSpace M (Deg M) (Deg M)) F →
        (∀ i : N M, i < n → ∃ U, Strict M (Deg M) L (Deg M) U ∧
          Pushes M (Deg M) L (Deg M) U (read M F i.v)) →
        ∃ G W, WitnessBank M G ∧
          (∀ i : N M, i < n → read M G i.v = read M F i.v ∧
            Pushes M (Deg M) L (Deg M) (read M W i.v) (read M F i.v) ∧
            ∀ U, Ultra M (Deg M) U → Pushes M (Deg M) L (Deg M) U (read M F i.v) →
              U = read M W i.v) ∧
          FiniteTensorRoster M (MarginalBank M G L) W ∧
          (∀ A, M.sub A (Arrays M (0 : N M).v) →
            (M.mem A (Marginal M G L 0) ↔ M.mem M.empty A)) ∧
          (∀ i : N M, i < n → ExtendLaw M i (Marginal M G L i) (read M W i.v)
            (Marginal M G L (S i))) ∧
          Strict M (Deg M) L (Arrays M n.v) (Marginal M G L n) ∧
          Maps M (Deg M) (Arrays M n.v) (PrefixOnlyGraph M G n) ∧
          Pushes M (Deg M) L (Arrays M n.v) (Marginal M G L n) (PrefixOnlyGraph M G n)) ∧
      (∀ F, WitnessBank M F → (∀ n : N M, ∃ U, Strict M (Deg M) L (Deg M) U ∧
          Pushes M (Deg M) L (Deg M) U (read M F n.v)) →
        ∃ W laws, GenuineRepresentingRows M laws W ∧
        (∀ n : N M, Pushes M (Deg M) L (Deg M) (read M W n.v) (read M F n.v)) ∧
        Strict M (Deg M) L (Arrays M M.omega) (ActualDegreeFull M laws) ∧
        Maps M (Deg M) (Arrays M M.omega) (FullOutcomeGraph M F) ∧
        Pushes M (Deg M) L (Arrays M M.omega) (ActualDegreeFull M laws) (FullOutcomeGraph M F) ∧
        (∀ laws', GenuineRepresentingRows M laws' W → ActualDegreeFull M laws = ActualDegreeFull M laws') ∧
        (∀ i : N M, ∀ U, Ultra M (Deg M) U →
          Pushes M (Deg M) L (Deg M) U (read M F i.v) → U = read M W i.v) ∧
        FiniteTensorRoster M (MarginalBank M F L) W ∧
        (∀ A, M.sub A (Arrays M (0 : N M).v) →
          (M.mem A (Marginal M F L 0) ↔ M.mem M.empty A)) ∧
        (∀ n : N M, ExtendLaw M n (Marginal M F L n) (read M W n.v)
          (Marginal M F L (S n))) ∧
        (∀ n : N M, Strict M (Deg M) L (Arrays M n.v) (Marginal M F L n) ∧
          Maps M (Deg M) (Arrays M n.v) (PrefixOnlyGraph M F n) ∧
          Pushes M (Deg M) L (Arrays M n.v) (Marginal M F L n) (PrefixOnlyGraph M F n) ∧
          Pushes M (Arrays M M.omega) (ActualDegreeFull M laws)
            (Arrays M n.v) (Marginal M F L n) (PrefixRestriction M n.v M.omega)) ∧
        ∀ U, Ultra M (Arrays M M.omega) U → InitialLaw M U (MarginalBank M F L) →
          U = ActualDegreeFull M laws) := by
  have nf : ¬ IU881.Freeze.failureCode M := IU881.Freeze.no_failureCode M ad
  obtain ⟨L,l,m,rev,sh,bin,seq⟩ := Client.one_sided_absorption_of_no_failureCode M ad nf
  have rep := Client.strict_predecessor_representation ad nf l m
  refine ⟨L,l,m,?_,?_,?_,?_,?_,sh,bin,?_,?_⟩
  · intro K k t
    exact law_extensionality k l fun A h => (t A h).trans (m A h).symm
  · intro W w
    refine ⟨fun s => ⟨s.2.1,rep W s⟩,?_⟩
    rintro ⟨proj,μ,p,r⟩
    exact (represented_project_iff_strict ad l m w p r).mp proj
  · intro f g
    obtain ⟨U,u,h⟩ := push_along l g
    rw [← imageLaw_unique l g u h]
    refine ⟨u,h,rep U,?_⟩
    rintro ⟨μ,p,r⟩
    exact (represented_project_iff_strict ad l m u p r).mp ⟨f,g,h⟩
  · intro W f T s g h t
    obtain ⟨μ,p,r⟩ := rep W s
    exact pair_projects s.1 l m g h (uniform_sections_of_representation ad l m p r) t
  · intro Y V v np
    obtain ⟨T,t,s⟩ := rev Y V v np
    refine ⟨⟨T,t⟩,fun R r => ?_⟩
    have eq : R = T := law_extensionality r.1 t.1 fun A h =>
      (r.2 A h).trans (t.2 A h).symm
    rwa [eq]
  · intro n F f h
    obtain ⟨G,g,agree,allRows⟩ := finite_extension l m n f h
    obtain ⟨W,laws,r,p,s,_⟩ := seq G g allRows
    obtain ⟨roster,empty,step,stages,_⟩ := finite_prefixes ad l m g r p s
    obtain ⟨a,b,c,_⟩ := stages n
    refine ⟨G,W,g,?_,roster,empty,fun i _ => step i,a,b,c⟩
    intro i hi
    refine ⟨agree i hi,?_,?_⟩
    · rw [← agree i hi]
      exact p i
    · rw [← agree i hi]
      exact factor_agreement l g r p i
  · intro F f h
    obtain ⟨W,laws,r,p,s,g,q,uniq⟩ := seq F f h
    exact ⟨W,laws,r,p,s,g,q,uniq,factor_agreement l f r p,finite_prefixes ad l m f r p s⟩

end IU862
end
