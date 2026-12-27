import S852Sampler
import IU851Representation

/-! InvariantChoice.tex, inv:l:bound. The conclusion quantifies
over the entire fibre. The bound is a single graph on the model's
own omega. Its eventuality thresholds may depend on the representative. -/
open IU16410 IU823FO
noncomputable section
namespace IU852FO
universe u

theorem printed_bounding_8_5_2
    (M : Model.{u}) (ad : AD M) (Y q W : M.obj)
    (onto : IU851.Surjection M Y q)
    (small : IU851.CountableFibres M Y q)
    (ultra : IU851.Ultra M Y W)
    (commutes : IU851.Commutes M Y W)
    (g : M.obj) (assign : Assignment M g) :
    ∃ h : M.obj, Graph (val M h) h ∧
      IU851.Often M W (fun y => ∀ t, M.mem t (IU851.fibre M q y) →
        ∃ k : N M, ∀ n : N M, k ≤ n → val M (read M g t) n ≤ val M h n) := by
  obtain ⟨μ,p,e⟩ := (IU851.printed_representation_8_5_1 M ad Y q W onto small ultra).mp commutes
  have rep : RepresentsBy M Y q W μ := ⟨p,e⟩
  obtain ⟨coin,f,_⟩ := IU851.Join.fair_existsUnique ad
  obtain ⟨s,into,samples⟩ := Sampler.internal_sampler M μ coin p f
  obtain ⟨h,hg,_,_,_,push⟩ :=
    all_fibres_on_fair_tapes M ad Y q g s coin onto small assign into f
  exact ⟨h,hg,(push W μ rep samples).2⟩

end IU852FO
