module
public import StrictRemaining14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
variable {n d : ℕ} {K : Type} [Field K] [Algebra ℂ K]

theorem translate_independent {a : Fin d → K} (ha : AlgebraicIndependent ℂ a) (t : Fin d → ℂ) :
    AlgebraicIndependent ℂ (fun j => a j - algebraMap ℂ K (t j)) := by
  let ψ (u : Fin d → ℂ) := aeval (R := ℂ) (fun j => MvPolynomial.X j + C (u j))
  have eq : (ψ t).comp (ψ (-t)) = AlgHom.id ℂ (MvPolynomial (Fin d) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [ψ]
  have inj : Function.Injective (ψ (-t)) := fun P Q h => by
    have hh := congrArg (ψ t) h
    simpa only [← AlgHom.comp_apply,eq,AlgHom.id_apply] using hh
  have comp : (aeval a).comp (ψ (-t)) = aeval (R := ℂ) (fun j => a j - algebraMap ℂ K (t j)) := by
    ext j
    simp [ψ,sub_eq_add_neg]
  apply algebraicIndependent_iff_injective_aeval.mpr
  rw [← comp]
  exact (algebraicIndependent_iff_injective_aeval.mp ha).comp inj

/-- Any countable configuration in the dominant signal space is realized
on W after one common translation. No Chevalley/open-image axiom. -/
theorem signal_translation {W : Set (Point n)} (hc : ClosedG W)
    {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]
    {q : (Point n → ℂ) →ₐ[ℂ] K} (hq : Generic W q) (s : Fin d → Signals n)
    (ind : AlgebraicIndependent ℂ (fun j => values q (s j))) (r : ℕ → Vec d) :
    ∃ c : Vec d, ∀ m, ∃ p ∈ W, ∀ j, signals p (s j) = c j + r m j := by
  classical
  obtain ⟨D,hD,record⟩ := record_equations hq signals
  let D' := D ∪ range (fun p : ℕ × Fin d => r p.1 p.2)
  have count : D'.Countable := hD.union (countable_range _)
  obtain ⟨c,mv⟩ := fixed_vec (K := K) d D' count
  refine ⟨c,fun m => ?_⟩
  obtain ⟨e,hfix,hmove⟩ := mv _ (translate_independent ind (r m))
  obtain ⟨p,hp⟩ := (specialized_irred hc (record e (fun z hz => hfix z (.inl hz)))).1
  refine ⟨p,hp.1,fun j => ?_⟩
  have fix : e (r m j) = algebraMap ℂ K (r m j) := hfix _ (.inr ⟨(m,j),rfl⟩)
  have he : e (c j + r m j) = values q (s j) := by rw [map_add,hmove,fix,sub_add_cancel]
  have hh := hp.2 (MvPolynomial.X (s j) - C (c j+r m j))
    (by simp only [map_sub,eval₂Hom_X',eval₂Hom_C,he,values,sub_self])
  simpa only [map_sub,eval_X,eval_C,sub_eq_zero] using hh

theorem dense_dominant_signals {W : Set (Point n)} (hc : ClosedG W) (hir : Irred W)
    (s : Fin d → Signals n) (dom : Dominant W (fun p j => signals p (s j))) :
    Dense ((fun p j => signals p (s j)) '' W) := by
  classical
  apply with_generic hir
  intro L _ _ _ q hq
  have ind : AlgebraicIndependent ℂ (fun j => values q (s j)) := by
    apply indep_of_dominant dom
    intro f hf he
    obtain ⟨g,r,pg,_,ha⟩ := regular_poly (fun i => signal_regular (s i)) hf
    have eq := q_zero hq (f := (fun p => f (fun i => signals p (s i))) * (fun p => r (coords p)))
      (g := fun p => g (coords p)) (fun p hp => (ha p (hc.1 p hp)).2)
    rw [map_mul,he,zero_mul] at eq
    intro p hp
    exact (mul_eq_zero.mp (((ha p (hc.1 p hp)).2).trans (hq.2 _ pg eq.symm p hp))).resolve_right
      (ha p (hc.1 p hp)).1
  obtain ⟨r,hr⟩ := TopologicalSpace.exists_dense_seq (Vec d)
  obtain ⟨c,hc⟩ := signal_translation hc hq s ind r
  have d' : DenseRange (fun m => c + r m) := by
    have ds : DenseRange (fun x : Vec d => c+x) := (Function.Surjective.denseRange
      (fun y => ⟨y-c,by abel⟩))
    exact ds.comp hr (continuous_const.add continuous_id)
  apply d'.mono
  rintro _ ⟨m,rfl⟩
  obtain ⟨p,hp,he⟩ := hc m
  exact ⟨p,hp,funext he⟩

end EAC.ResultI.StrictCone
end
