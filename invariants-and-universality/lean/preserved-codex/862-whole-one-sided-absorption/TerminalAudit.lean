import IU862OneSidedAbsorption
open IU16410 IU823FO IU882
open IU862.Native IU862.Native.Arithmetic IU862.Native.Iteration
open IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.universes true
set_option pp.maxSteps 500000
set_option maxRecDepth 7200
set_option maxHeartbeats 5400000
#check (IU881.Freeze.no_failureCode.{u} :
  ∀ M : Model.{u}, AD M → ¬ IU881.Freeze.failureCode M)
#check (IU862.Client.one_sided_absorption_of_no_failureCode.{u} :
  ∀ M : Model.{u}, AD M → (¬ IU881.Freeze.failureCode M) →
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
        ∀ laws', GenuineRepresentingRows M laws' W → ActualDegreeFull M laws = ActualDegreeFull M laws'))
#check (IU862.printed_one_sided_absorption_8_6_2.{u} :
  ∀ M : Model.{u}, AD M →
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
          U = ActualDegreeFull M laws))
#check IU862.printed_one_sided_absorption_8_6_2
#print axioms IU862.law_extensionality
#print axioms IU862.factor_agreement
#print axioms IU862.finite_prefixes
#print axioms IU862.finite_extension
#print axioms IU862.printed_one_sided_absorption_8_6_2
