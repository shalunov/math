import IU822Survive
import IU822Readout
import IU822Next
import IU822Projection

namespace IU822Internal
open FirstOrder FirstOrder.Language DiagProb
universe u
variable {M : Type u} [L.Structure M]

theorem zf_path_selector (h : M ⊨ zf) {A μ β P s G D : M}
    (hwin : ∀ z, baire z → followsI z s → solovay A μ β P z)
    (hg : enveloped s G) (hD : ∀ r, mem r D → survives s G r) :
    sub D P ∧ ∃ R C, graph R D C ∧
      (∀ r w, mem r D → app R r w → winningCode A r w) ∧ pieceContinuous D R := by
  obtain ⟨T,hT⟩ := zf_branchRelation h s G D
  refine zf_readout h (T := T) (G := G) hwin (fun r hr => (hD r hr).1) ?_ ?_ ?_
  · intro r hr
    obtain ⟨z,hz⟩ := zf_branchPlay h s G r
    exact ⟨z,(hT r z).mpr ⟨hr,hz⟩⟩
  · intro r z hr ha
    have hz := ((hT r z).mp ha).2
    exact ⟨hz.1,hz.follows h hg (hD r hr)⟩
  · intro r z i hr ha hi
    have hz := ((hT r z).mp ha).2
    obtain ⟨n,hn,he⟩ := hz.stable h hg (hD r hr) i hi
    exact ⟨n,hn,fun x y hx hy => he x y (hD x hx).1 ((hT x y).mp hy).2⟩

/-- For each prescribed internal Borel law, specialize the game to winning
records. Costs are indexed by the finite history of pairs of bits. The
second budget pays for open approximation errors for all finite plays. -/
theorem ad_measure_lookup (h : M ⊨ zf) (had : internalAD M) (A : M) {μ : M}
    (hm : borelProbability μ) :
    ∃ c E, binary c ∧ conull μ E ∧ ∀ r, mem r E → lookupDomain A c r := by
  refine ad_maximal_continuous h had hm ?_
  intro P v hP hv hp
  obtain ⟨β,Y,hβ,hpos,hcost⟩ := zf_budget h hm hv hp
  obtain ⟨s,hs,hwin⟩ := ad_solovay h had A hm hβ hcost hP.1
  obtain ⟨b,hb,hpb,hbig⟩ := zf_projection h hm hβ
    (fun k a hk ha => ⟨(hpos k a hk ha).1,(hpos k a hk ha).2.1⟩) hs hwin
  obtain ⟨G,D,x,hg,hd,hx,hpx,hD⟩ := ad_surviving h had hm hb hpb hbig
  obtain ⟨hsub,R,C,hgraph,hrecord,hcont⟩ := zf_path_selector h hwin hg hD
  exact ⟨D,x,R,C,hd,hsub,hx,hpx,hgraph,hrecord,hcont⟩

theorem internal_measure_diagonal (h : M ⊨ zf) (had : internalAD M)
    {A H μ : M} (ht : coneTest A H) (hm : borelProbability μ) :
    ∃ c E, binary c ∧ conull μ E ∧ ∀ r d, mem r E → degree d → aboveJoin d c r →
      (row A r d ↔ mem r H) := by
  obtain ⟨c,E,hc,hE,hlookup⟩ := ad_measure_lookup h had A hm
  exact ⟨c,E,hc,hE,fun r d hr => (hlookup r hr).diagonal h ht d⟩

end IU822Internal
