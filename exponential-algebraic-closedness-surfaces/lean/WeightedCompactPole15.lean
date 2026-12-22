module
public import WeightedBoundarySelection15
public import StrictTropDetect14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Weighted15
variable {n:ℕ} {M I:Type} [TopologicalSpace M] [CompactSpace M]

theorem free_row_unbounded {V:Set (Point n)} (h:Hyp V) (a:Row n) (an:a≠0)
    (C:ℝ) : ∃p∈V,C<‖lin a p.1‖ := by
  classical
  apply with_generic h.2.1
  intro K _ _ _ q hq
  let A : Rows 1 n:=fun _=>a
  have ind := single_independence h.1 hq A (.inl 0) (fun c=>(h.2.2.1 a an c).1)
  have tr : Transcendental ℂ (values q (row a)) := algebraicIndependent_unique_type_iff.mp ind
  obtain ⟨c,lattice⟩:=StrictCone.signal_lattice h.1 hq (row a) tr
  obtain ⟨N,big⟩:=exists_nat_gt (C+‖c‖)
  obtain ⟨p,hp,e⟩:=lattice N
  change lin a p.1=c+N at e
  refine ⟨p,hp,?_⟩
  have bound : (N:ℝ)≤‖lin a p.1‖+‖c‖ := by
    rw [e];simpa only [add_sub_cancel_left,Complex.norm_natCast] using norm_sub_le (c+(N:ℂ)) c
  linarith

theorem bounded_of_local_extensions (D:Set M) (f:M→ℂ)
    (extend:∀p,∃g:M→ℂ, ContinuousAt g p ∧ f =ᶠ[𝓝[D] p] g) :
    ∃ C:ℝ,∀p∈D,‖f p‖≤C := by
  classical
  choose g cont agree using extend
  let B (p:M):=‖g p p‖+1
  have localBound (p:M) : ∀ᶠ x in 𝓝 p,x∈D→‖f x‖≤B p := by
    rw [← eventually_nhdsWithin_iff]
    filter_upwards [agree p,((cont p).norm.eventually_lt_const (show ‖g p p‖<B p by dsimp [B];linarith)).filter_mono nhdsWithin_le_nhds] with x eq lt
    rw [eq];exact lt.le
  let U(p:M):={x:M|x∈D→‖f x‖≤B p}
  obtain ⟨T,_,cover⟩:=isCompact_univ.elim_nhds_subcover U (fun p _=>localBound p)
  refine ⟨∑q∈T, B q,?_⟩
  intro x hx
  obtain ⟨q,hq⟩:=mem_iUnion.mp (cover (mem_univ x))
  obtain ⟨hq',bound⟩:=mem_iUnion.mp hq
  exact (bound hx).trans (Finset.single_le_sum (fun q _=>by dsimp [B];positivity) hq')

/-- A genuinely nonconstant physical row cannot be bounded on every
component of a compact model: the local unit-times-monomial presentations
would otherwise extend it continuously even at boundary crossings. -/
theorem boundary_has_pole {V:Set (Point n)} (h:Hyp V) (a:Row n) (an:a≠0)
    (D:Set M) (x:M→Vec n) (covers:∀p∈V,∃c∈D,x c=p.1) (ord:I→ℤ)
    (localForm:∀p:M, ∃(s:Finset I) (g:M→ℂ) (z:I→M→ℂ),
      ContinuousAt g p ∧ (∀j∈s,ContinuousAt (z j) p) ∧
      ∀ᶠ q in 𝓝[D] p, lin a (x q)=g q*∏j∈s,(z j q)^(-ord j)) :
    ∃j,0<ord j := by
  classical
  by_contra! no
  have ext (p:M) : ∃g:M→ℂ,ContinuousAt g p ∧ (fun q=>lin a (x q)) =ᶠ[𝓝[D] p] g := by
    obtain ⟨s,g,z,cg,cz,data⟩:=localForm p
    refine ⟨fun q=>g q*∏j∈s,(z j q)^(-ord j).toNat,cg.mul ?_,?_⟩
    · exact tendsto_finsetProd s (fun j hj=>(cz j hj).pow _)
    · filter_upwards [data] with q e
      rw [e]
      congr 1
      exact Finset.prod_congr rfl (fun j _=>by
        rw [←zpow_natCast,Int.toNat_of_nonneg (neg_nonneg.mpr (no j))])
  obtain ⟨C,bound⟩:=bounded_of_local_extensions D _ ext
  obtain ⟨p,hp,hu⟩:=free_row_unbounded h a an C
  obtain ⟨q,hq,eq⟩:=covers p hp
  exact hu.not_ge (eq ▸ bound q hq)

end EAC.ResultI.Weighted15
end
