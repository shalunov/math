import BVis
import BSimultaneous

namespace Blocks.System
open scoped Classical
variable {k I : Type} [Field k] [Countable k] [MeasurableSpace k] [MeasurableSingletonClass k]
    {lie : Bool} {T : Set (Term k × Term k)} {n m l : ℕ}
    {P : I → Sheet k (ℕ → k) ℝ ℕ} (A : System P lie T n)
    {Φ : A.E.V →ₗ[k] (ℕ → k) × (ℕ → k)}

theorem value_measurable (he : Exact lie T n) (hv : A.Visible Φ) (x : A.Words m) :
    Measurable (fun v => Φ (A.atV v x)) := by
  have h : ∀ j : Fin m, MeasurableSet {v : Params m | v j ∈ Set.range v} := by
    intro j
    have eq : {v : Params m | v j ∈ Set.range v} = Set.univ :=
      Set.eq_univ_of_forall fun _ => Set.mem_range_self _
    rw [eq]
    exact MeasurableSet.univ
  simpa only [A.supported] using A.cut_measurable he hv Set.range h x

theorem mem_measurable (he : Exact lie T n) (hΦ : A.Agrees Φ) (hv : A.Visible Φ)
    (hg : Guard P) (x : A.Words m) : MeasurableSet {v | A.atV v x ∈ A.K} := by
  simp only [A.criterion hΦ x,Set.ofPred_forall]
  refine MeasurableSet.iInter (fun l => MeasurableSet.iInter (fun t => ?_))
  have mt : Measurable (fun v : Params m => v ∘ (t : Fin l → Fin m)) :=
    Measurable.of_eval fun j => measurable_pi_apply (t j)
  have hs (j : Fin m) : MeasurableSet {v : Params m | v j ∈ Set.range (v ∘ t)} := by
    change MeasurableSet {v : Params m | ∃ a, v (t a) = v j}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun a =>
      measurableSet_eq_fun (measurable_pi_apply (t a)) (measurable_pi_apply j)
  have h := A.cut_measurable he hv (fun v => Set.range (v ∘ t)) hs x
  simp only [imp_iff_not_or]
  exact (mt (hg l)).compl.union (measurableSet_eq_fun h.snd measurable_const)

theorem eq_measurable (he : Exact lie T n) (hΦ : A.Agrees Φ) (hv : A.Visible Φ)
    (hg : Guard P) (x : A.Words m) (y : A.Words l) :
    MeasurableSet {p : Params m × Params l | A.valQ p.1 x = A.valQ p.2 y} := by
  obtain ⟨a,b,hab⟩ := A.append_words x y
  have eq : {p : Params m × Params l | A.valQ p.1 x = A.valQ p.2 y} =
      (fun p : Params m × Params l => Fin.append p.1 p.2) ⁻¹'
      {v | A.atV v (a-b) ∈ A.K} := by
    ext p
    change A.K.mkQ (A.atV p.1 x) = A.K.mkQ (A.atV p.2 y) ↔ A.atV (Fin.append p.1 p.2) (a-b) ∈ A.K
    rw [← sub_eq_zero,← map_sub,mkQ_zero,map_sub,(hab _ _).1,(hab _ _).2]
  rw [eq]
  exact append_measurable (A.mem_measurable he hΦ hv hg _)

end Blocks.System
