module
public import StrictFirstPhysicalUpper16
public import ECCountUniformZeroDepth16
public import WeightedAffineTail16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Metric Real MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Block16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Normal14 Return14 Leaf16 Leaf16.First StrictCone StrictCone.Freeze15 Divisor16
variable {n:ℕ}{V:Set (Point n)}
theorem zero_plane_depth (sf:Surface V)(w:WeightedContact V)(wb:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O):
    ∃U:Set Plane,IsOpen U ∧ planeCenter v∈U∧∀p:Ring w,p≠0→∃m:ℕ,∀K⊆U,IsCompact K→
      Tendsto (fun t:ℂ=>volume {x∈K|‖clockRead (addClosure V) p t (jointPhysical w (vecClock (t,x)))‖≤exp (-(m:ℝ)*depth t)})
        (𝓝[≠]0) (𝓝 0):=by
  obtain ⟨U,op,ctr,depths⟩:=fixed_zero_depth sf w wb v vi
  have eq:⇑(MeasurableEquiv.piFinTwo (fun _:Fin 2=>ℂ)).symm=pairVec:=by funext y i;fin_cases i <;>rfl
  have mp:MeasurePreserving pairVec volume volume:=eq ▸ (volume_preserving_piFinTwo (fun _:Fin 2=>ℂ)).symm
  have emb:MeasurableEmbedding pairVec:=eq ▸ (MeasurableEquiv.piFinTwo (fun _:Fin 2=>ℂ)).symm.measurableEmbedding
  have cont:Continuous pairVec:=by apply continuous_pi;intro i;fin_cases i;exact continuous_fst;exact continuous_snd
  have inj:Function.Injective pairVec:=emb.injective
  refine ⟨pairVec ⁻¹' U,op.preimage cont,?_,?_⟩
  · change pairVec (planeCenter v)∈U;rw [pairVec_center];exact ctr
  intro p pn;obtain ⟨m,go⟩:=depths p pn;refine ⟨m,?_⟩;intro K inc compact
  have ready:=go (pairVec '' K) (Set.image_subset_iff.mpr inc) (compact.image cont)
  apply ready.congr';filter_upwards with t
  let Y:Set (Vec 2):={x∈pairVec '' K|‖clockRead _ p t (restored w t x)‖≤exp (-(m:ℝ)*depth t)}
  have same:pairVec ⁻¹' Y={x∈K|‖clockRead _ p t (jointPhysical w (vecClock (t,x)))‖≤exp (-(m:ℝ)*depth t)}:=by
    ext x;change (pairVec x∈pairVec '' K ∧_)↔_;constructor
    · rintro ⟨⟨u,uk,e⟩,dep⟩;exact ⟨inj e ▸ uk,dep⟩
    · rintro ⟨xk,dep⟩;exact ⟨⟨x,xk,rfl⟩,dep⟩
  rw [←same];exact (mp.measure_preimage_emb emb Y).symm
end EAC.ResultI.Weighted15.Block16
end

