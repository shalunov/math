import IU862CompactImage
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200


theorem repeated_probabilities {μ : M.obj} (m : BorelProbability M μ) :
    CodedRowProbabilities M (ActualBorel M) (repeatGraph M μ) := by
  refine ⟨repeatGraph_maps ((mapSpace_spec _ _ _).mpr m.1),native_borel_cylinder,?_,?_⟩
  · intro i
    rw [repeatGraph_read,m.2.2.1]
  · intro n E F G _ f g partition disjoint
    have e : E = TapeUnion M F G := M.ext _ _ (fun z => (partition z).trans (tapeUnion_spec _ _ _).symm)
    rw [repeatGraph_read,e,probability_add_two m f g disjoint,
      cutOperator_read false (m.1.2 _ f) (m.1.2 _ g)]

theorem first_row_marginal {laws : M.obj} (ad : AD M)
    (p : CodedRowProbabilities M (ActualBorel M) laws)
    (m : BorelProbability M (read M laws (0 : N M).v)) :
    ∃ f, Maps M (C M) (C M) f ∧
      (∀ E, ModelOpen M E → ModelOpen M (inv M (C M) f E)) ∧
      ∀ E, M.mem E (ActualBorel M) → read M (read M laws (0 : N M).v) E =
        read M (ActualMeasure M (ProductClopen M laws)) (inv M (C M) f E) := by
  have d := IU881.rowV (RV.view (V.root M)) (Num.const 0)
  have k (n : N M) : ∃ j, ∀ x y, TapePrefix M j x y →
      TapePrefix M n (IU881.row M x 0) (IU881.row M y 0) := by
    refine ⟨FirstRowAddr n,fun x y h i hi => ?_⟩
    rw [firstRowTape_bits,firstRowTape_bits]
    exact h _ (firstRowAddr_strict hi)
  obtain ⟨f,g,c,r⟩ := continuous_tape_graph (F := fun x => IU881.row M x 0) d k
  obtain ⟨ν,v,e⟩ := continuous_probability g c (actual_borel_product_probability ad p).1
  suffices ν = read M laws (0 : N M).v by subst ν; exact ⟨f,g,c,e⟩
  apply probability_eq_of_cylinders v m
  intro n x
  have b := native_borel_cylinder n x
  obtain ⟨E,h,s,w⟩ := clopen_rectangle ad p m (tapeCylinder_clopen n x) (clopen_full M)
  have eq : inv M (C M) f (TapeCylinder M n x) = E := by
    apply M.ext
    intro y
    by_cases hy : M.mem y (C M)
    · obtain ⟨z,rfl⟩ := native_point hy
      rw [inv_spec,and_iff_right hy,r,s,and_iff_left ((C_spec _).mpr ⟨_,rfl⟩)]
    · exact iff_of_false (fun t => hy (inv_sub _ _ _ _ t)) (fun t => hy (h.1 _ t))
  rw [e _ b,eq,w,(actual_borel_product_probability ad
    (shifted_row_probabilities p 1)).1.2.2.1,cut_mul_one (m.1.2 _ b)]

theorem positive_projected {laws μ f E : M.obj} (ad : AD M)
    (p : CodedRowProbabilities M (ActualBorel M) laws)
    (mf : Maps M (C M) (C M) f)
    (c : ∀ A, ModelOpen M A → ModelOpen M (inv M (C M) f A))
    (r : ∀ A, M.mem A (ActualBorel M) → read M μ A =
      read M (ActualMeasure M (ProductClopen M laws)) (inv M (C M) f A))
    (pos : OuterCandidate M (ProductClopen M laws) (inv M (C M) f E) ≠ M.empty) :
    ∃ H, M.mem H (ActualBorel M) ∧ ModelOpen M (ClopenDiff M (C M) H) ∧
      read M μ H ≠ M.empty ∧ M.sub H E := by
  let O := OuterCandidate M (ProductClopen M laws) (inv M (C M) f E)
  obtain ⟨z,hz⟩ := Classical.byContradiction (p := ∃ z, M.mem z O)
    (fun k => pos (M.ext _ _ (fun x => ⟨fun h => (k ⟨x,h⟩).elim,fun h => (M.empty_spec x h).elim⟩)))
  let q := qRead M z
  have e := qCode_read (((numerical_cut_spec _).mp (outer_candidate_mem _ _)).1 _ hz)
  have a : cutHas O q := by rwa [cutHas,e]
  obtain ⟨K,b,o,k,h⟩ := compact_inner_from_internal_AD p ad bounded_cut_cancel (inv_sub _ _ _) a
  obtain ⟨H,u,l,v⟩ := closed_image ((actualBorel_spec _).mp b).1 o mf c
  have t : M.sub K (inv M (C M) f H) :=
    fun x hx => (inv_spec _ _ _ _).mpr ⟨((inv_spec _ _ _ _).mp (k _ hx)).1,(v _).mpr ⟨x,hx,rfl⟩⟩
  refine ⟨H,u,l,?_,?_⟩
  · rw [r _ u]
    have j := probability_mono (actual_borel_product_probability ad p).1 b (preim_borel mf c u) t
    have z' := j _ (h _ ((rationalCut_has _ _).mpr (q_half_lt q)))
    intro no
    rw [no] at z'
    exact M.empty_spec _ z'
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (v y).mp hy
    exact ((inv_spec _ _ _ _).mp (k _ hx)).2

/-- A closed positive witness on one side of each internal event, for
any native Borel probability. This uses the product credit game only on
an actual first-coordinate preimage, then projects its closed witness. -/
theorem closed_alternative {μ : M.obj} (ad : AD M) (m : BorelProbability M μ) (E : M.obj) :
    ∃ H, M.mem H (ActualBorel M) ∧ ModelOpen M (ClopenDiff M (C M) H) ∧
      read M μ H ≠ M.empty ∧ (M.sub H E ∨ M.sub H (ClopenDiff M (C M) E)) := by
  let laws := repeatGraph M μ
  have p := repeated_probabilities m
  have b : BorelProbability M (read M laws (0 : N M).v) := by
    rw [repeatGraph_read]; exact m
  obtain ⟨f,g,c,r⟩ := first_row_marginal ad p b
  rw [repeatGraph_read] at r
  by_cases z : OuterCandidate M (ProductClopen M laws) (inv M (C M) f E) = M.empty
  · have nz : OuterCandidate M (ProductClopen M laws)
        (inv M (C M) f (ClopenDiff M (C M) E)) ≠ M.empty := by
      intro t
      obtain ⟨x,h,k⟩ := positive_outside_two_null p (inv_sub _ _ _) (inv_sub _ _ _) z t
      have xC : M.mem x.v (C M) := (C_spec _).mpr ⟨x,rfl⟩
      exact k ((inv_spec _ _ _ _).mpr ⟨xC,(clopenDiff_spec _ _ _).mpr ⟨g.2 _ xC,
        fun e => h ((inv_spec _ _ _ _).mpr ⟨xC,e⟩)⟩⟩)
    obtain ⟨H,u,l,v,t⟩ := positive_projected ad p g c r nz
    exact ⟨H,u,l,v,.inr t⟩
  · obtain ⟨H,u,l,v,t⟩ := positive_projected ad p g c r z
    exact ⟨H,u,l,v,.inl t⟩

end IU862.Native.Bridge
end
