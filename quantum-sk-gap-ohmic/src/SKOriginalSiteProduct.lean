module
public import SKFreeProduct
public import SKReplicaTilt

@[expose] public section
noncomputable section
open MeasureTheory Filter Micro
open scoped Classical
namespace SK
namespace ProjectedOverlap

/-- Sitewise coordinates of the actual clamped continuum path. The
choice of the measurable rail space is exactly the one used by
the original Pass6 free block proof. -/
def siteRails {n : ℕ} (x : Rail n) : Fin n→Rail 1 :=
  fun i t _=>x t i

theorem siteRails_meas (n : ℕ) : Measurable (siteRails (n:=n)) :=
  Measurable.of_eval fun i=>Measurable.of_eval fun t=>
    Measurable.of_eval fun _=>(measurable_pi_apply i).comp (measurable_pi_apply t)

def siteHistory (β : ℝ) (n : ℕ) := siteRails (n:=n) ∘ rail β

theorem siteHistory_meas (β : ℝ) (n : ℕ) : Measurable (siteHistory β n) :=
  (siteRails_meas n).comp (rail_m β)

private theorem split_stitch (β : ℝ) (n : ℕ) (z : History n × History 1) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>Rail 1) (Fin.last n))
      (siteRails (stitch β z)) = (rail β z.2,siteHistory β n z.1) := by
  apply Prod.ext
  · funext t j
    have e : j=(0:Fin 1) := Subsingleton.elim _ _
    subst j
    change (stitch β z t) (Fin.last n) = rail β z.2 t 0
    change (Fin.append (rail β z.1 t) (rail β z.2 t)) (Fin.last n)=_
    have hh : Fin.last n=Fin.natAdd n (0:Fin 1) := Fin.ext rfl
    rw [hh,Fin.append_right]
  · funext i t j
    change (stitch β z t) ((Fin.last n).succAbove i) = rail β z.1 t i
    rw [Fin.succAbove_last_apply]
    change (Fin.append (rail β z.1 t) (rail β z.2 t)) (Fin.castAdd 1 i)=_
    rw [Fin.append_left]

/-- The original n-spin free continuum loop law, under its actual
sitewise rail map, is the iid product of the exact one-spin free
continuum law. No replacement of clocks or jump activity is used. -/
theorem free_site_product {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) (n : ℕ) :
    (freeLoops n Γ β).map (siteHistory β n) =
      iidPaths ((freeLoops 1 Γ β).map (rail β)) n := by
  let ν := (freeLoops 1 Γ β).map (rail β)
  have := free_prob hg hb 1
  have hν : IsProbabilityMeasure ν := ((Measure.isProbabilityMeasure_map_iff (rail_m β).aemeasurable).2 inferInstance)
  change (freeLoops n Γ β).map (siteHistory β n) = iidPaths ν n
  induction n with
  | zero =>
    have := free_prob hg hb 0
    let q : Fin 0→Rail 1 := isEmptyElim
    have he : siteHistory β 0=fun _ : History 0=>q := by
      funext x i
      exact Fin.elim0 i
    rw [he,Measure.map_const,measure_univ,one_smul]
    exact (Measure.pi_of_empty (fun _ : Fin 0=>ν) q).symm
  | succ n ih =>
    have := free_prob hg hb n
    have := free_prob hg hb (n+1)
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>Rail 1) (Fin.last n)
    have eE : MeasurePreserving E (iidPaths ν (n+1)) (ν.prod (iidPaths ν n)) :=
      measurePreserving_piFinSuccAbove (fun _=>ν) (Fin.last n)
    apply E.measurableEmbedding.map_injective
    rw [eE.map_eq,Measure.map_map E.measurable (siteHistory_meas β (n+1))]
    have hES : Measurable (E ∘ siteRails (n:=n+1)) := E.measurable.comp (siteRails_meas _)
    change (freeLoops (n+1) Γ β).map ((E ∘ siteRails) ∘ rail β) = _
    rw [← Measure.map_map hES (rail_m β),free_block_law hg hb n 1,
      Measure.map_map hES (stitch_m β)]
    have hh : E ∘ siteRails ∘ stitch (m:=n) (n:=1) β =
        Prod.swap ∘ Prod.map (siteHistory β n) (rail β) := by
      funext z
      exact split_stitch β n z
    change (freePair n 1 Γ β).map (E ∘ siteRails ∘ stitch β)=_
    rw [hh,← Measure.map_map measurable_swap ((siteHistory_meas β n).prodMap (rail_m β))]
    unfold freePair
    rw [← Measure.map_prod_map _ _ (siteHistory_meas β n) (rail_m β),ih,
      Measure.prod_swap]

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.free_site_product

