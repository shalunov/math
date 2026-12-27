import P223Witness
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Project
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}

/-- Simultaneously compare essential and computed sites, preserving the
original graphs, the positive events and the actual output laws. -/
theorem common_lower_progress (ad : AD M) (c : CountableIn M I) (q : CountableIn M J)
    (a : M.obj) (f : Family M I J H) :
    ∃ S₀ K, Factors M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧
      Least M I J a H S₀ ∧ Computed M I J a H S₀ K ∧
      (∀ j, M.mem j J → ∃ g, IU222FO.Lists M g (fun x => C M I a (read M H j) (degree x))) ∧
      Typical M I (fun r => Domain M I J a H S₀ K r ∧
        (∀ U, M.sub U J → (∃ j, M.mem j U) →
          (Overlap M K U → Common M I a H U r) ∧
          (Common M I a H U r → Overlap M S₀ U)) ∧
        (∀ j, M.mem j J → (Overlap M S₀ (single M j) ↔ Common M I a H (single M j) r)) ∧
        (∀ U, Head M J U → (∃ j, M.mem j U) → ¬Common M I a H U r →
          ∀ i, (∀ j, M.mem j U → M.mem i (read M S₀ j)) →
          ∃ j, M.mem j U ∧ Residual M I a (read M H j) i)) ∧
      (∀ j k, M.mem j J → M.mem k J →
        (Disjoint M (read M S₀ j) (read M S₀ k) → PairLaw M I a (read M H j) (read M H k)) ∧
        (PairLaw M I a (read M H j) (read M H k) →
          Disjoint M (read M K j) (read M K k) ∧
          Typical M I (fun r => ¬Common M I a H (M.pair j k) r)) ∧
        ∀ L R B T p e, Matches M I a (read M H j) L R → Matches M I a (read M H k) B T →
          Emb M L p → Emb M B e →
          (PairWith M I a (read M H j) (read M H k) L R B T p e ↔
            PairLaw M I a (read M H j) (read M H k))) ∧
      (Pairwise M I J a H → Apart M J K) ∧
      (Apart M J S₀ → Pairwise M I J a H ∧ Samples M I J a H) ∧
      ((K = S₀ ∧ Supports M I J a H S₀ ∧ IU223FO.Path.Conclusion M I J a H S₀) ∨
        ∃ j i, M.mem j J ∧ M.mem i (read M S₀ j) ∧ Residual M I a (read M H j) i) := by
  obtain ⟨S₀,s,h,l,b⟩ := least_factors ad c q a f
  obtain ⟨K,k,t⟩ := computed_graph ad c q s b
  have u := domain ad c q f s t
  refine ⟨S₀,K,s,h,l,k,fun j hj => enumerate_constants ad c (f j hj) a,?_,?_,
    pairwise_apart_hits ad c f u,
    fun e => ⟨apart_pairwise ad s e,apart_samples ad c f s e⟩,
    read_or_residual ad c q f s k u⟩
  · apply u.imp
    intro r _ z
    exact ⟨z,fun _ => bounds z,fun _ hj => singleton_iff f z hj,
      fun _ g ne n _ m => gap_common ad c f s k z g.1 ne m n⟩
  intro i j hi hj
  exact ⟨disjoint_independent ad (s.2 _ hi).1 (s.2 _ hj).1,
    fun p => ⟨independent_disjoint_hits ad c f u hi hj p,independent_no_common ad c f u hi hj p⟩,
    fun _ _ _ _ _ _ => pair_alternatives ad c (f _ hi) (f _ hj)⟩

/-- The residual can be chosen at a pair of distinct, overlapping
essential masks whenever pairwise independence fails to give joint sampling. -/
theorem pairwise_residue (ad : AD M) (c : CountableIn M I) (q : CountableIn M J)
    (f : Family M I J H) (p : Pairwise M I J a H) :
    Samples M I J a H ∨ ∃ j k i, M.mem j J ∧ M.mem k J ∧ j ≠ k ∧
      Positive M (extended M I) (changed M I a (read M H j) i) ∧
      Positive M (extended M I) (changed M I a (read M H k) i) ∧
      (Residual M I a (read M H j) i ∨ Residual M I a (read M H k) i) := by
  obtain ⟨S₀,s,h,_,b⟩ := least_factors ad c q a f
  obtain ⟨K,k,t⟩ := computed_graph ad c q s b
  have u := domain ad c q f s t
  apply or_iff_not_imp_right.mpr
  intro no
  apply apart_samples ad c f s
  intro j l hj hl n i v w
  have hi := (s.2 j hj).1.1.1 i v
  exact no ⟨j,l,i,hj,hl,n,(h _ hj i hi).mp v,(h _ hl i hi).mp w,
    gap_pair ad c f s k u hj hl (p _ _ hj hl n) v w⟩

/-- Exact receiving edge for the shared producer. It consumes the actual
unary slices on this model. No assumption about a representative law or
countable capture is needed here. -/
theorem whole_from_finite_slices (M : Model.{u}) (ad : AD M) (sl : FiniteSlices M) :
    Whole M := (whole_iff M ad).mpr (no_one_of_slices sl)

end IU223FO.Project
