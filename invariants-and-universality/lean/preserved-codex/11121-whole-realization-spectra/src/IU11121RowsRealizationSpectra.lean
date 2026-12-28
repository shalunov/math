import IU11121RowsIterationReading
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
namespace IU11121.Spectra.FreshRows
noncomputable section

/-- Geometry of Measure Extensions, Theorem 11.12.1 (Realization spectra).
The same split iteration supplies both tests for the first model. The second
is its random extension, while the GCH construction supplies the third. -/
theorem realization_spectra : IU11121.RealizationSpectra := by
  intro con
  obtain ⟨V,ct,gch,std⟩ := normal_gch_ground con
  obtain ⟨Z,split⟩ := stationary_split V
  obtain ⟨it,G,_,gen,cw,norm,_⟩ := omegaTwo_extension V Z
  apply spectra_from_streams con (FinalModel gen) norm
  intro K X b c g μ Y e t u ν p q sq P Q left right
  exact ⟨iteration_graphs it std gch split gen sq P Q left right,
    iteration_reading it std gch split gen sq P Q left⟩

#check @realization_spectra
#print axioms realization_spectra
#print IU11121.RealizationSpectra
#print IU16410.ConZFC
#print IU11121.ThreeModels
#print IU11121.RandomOver
#print IU11121.FairProduct
#print IU11121.First
#print IU11121.Second
#print IU11121.Third
#print IU11121.Leb
#print IU11121.AllExtensions
#print IU11121.Enlarges
#print IU11121.Spectrum
#print IU11121.Standard
#print IU11121.Kernel
#print IU11121.AE
#print IU11121.Pure
#print IU11121.HasAtom
#print IU11121.ForGraphs
#print IU11121.Realizes
#print IU11121.Graph
#print IU11121.PQ
#print IU11121.VerticalNull
#print IU11121.HasExtreme
#print IU11121.Extreme
#print IU11121.DenseExtreme
#print IU11121.CommonSeed
#print IU11121.Atomless
#print IU11121.Sampler
#print IU11121.Read

end
end IU11121.Spectra.FreshRows
