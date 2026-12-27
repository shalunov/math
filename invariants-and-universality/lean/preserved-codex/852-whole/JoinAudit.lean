import S852Final
open IU16410 IU823FO IU852FO
universe u
#check (IU852FO.printed_bounding_8_5_2.{u} :
  ∀ (M : Model.{u}), AD M → ∀ Y q W : M.obj,
    IU851.Surjection M Y q → IU851.CountableFibres M Y q →
    IU851.Ultra M Y W → IU851.Commutes M Y W → ∀ g : M.obj,
    (IU851.GraphOn M (IU851.C M) g ∧ ∀ t, M.mem t (IU851.C M) →
      Graph (val M (read M g t)) (read M g t)) →
    ∃ h : M.obj, Graph (val M h) h ∧
      ∃ B, M.mem B W ∧ ∀ y, M.mem y B → ∀ t, M.mem t (IU851.fibre M q y) →
        ∃ k : N M, ∀ n : N M, k ≤ n → val M (read M g t) n ≤ val M h n)
#check IU851.printed_representation_8_5_1
#check IU851.Join.fair_existsUnique
#check IU852FO.Sampler.internal_sampler
#check IU852FO.all_fibres_on_fair_tapes
#print IU851.Commutes
#print IU851.Represents
#print IU851.CountableFibres
#print IU851.fibre
#print IU852FO.Assignment
#print IU852FO.RepresentsBy
#print IU852FO.Samples
#print axioms IU851.printed_representation_8_5_1
#print axioms IU851.Join.fair_existsUnique
#print axioms IU821FO.printed_local_selection_measure_821
#print axioms IU852FO.all_fibres_on_fair_tapes
#print axioms IU852FO.Sampler.internal_sampler
#print axioms IU852FO.printed_bounding_8_5_2
