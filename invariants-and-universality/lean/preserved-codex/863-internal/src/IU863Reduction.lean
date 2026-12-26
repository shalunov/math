import IU863Interpret
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 3300

open IU823FO Classical
namespace IU863
universe u
variable {M : Model.{u}}
noncomputable section

/-- A gap in moving from the individual section games to a common
    base, on one of the two internal relations used in the corollary. -/
def MovingObstruction (f : Real M → M.obj) :=
  ∃ R : M.obj, (OffGraph f R ∨ ∃ b, Restricted f b R) ∧
    (∀ r : Real M, ∃ c, EvalAt M R c r) ∧ ¬ Stable M R

/-- A disjoint family of finite sets within the prescribed join bound.
    Every fixed member has null probability. -/
def FiniteObstruction (f : Real M → M.obj) :=
  ∃ (b c : Real M) (g : Real M → M.obj), DMap g ∧
    (∀ r, FiniteSet (M:=M) (g r)) ∧
    (∀ r z, M.mem z (g r) → ∃ x, z = degree x ∧ Fiber f b r (join c r) x) ∧
    (∀ r s z, M.mem z (g r) → M.mem z (g s) → degree r = degree s) ∧
    (∀ z, AE (fun r => ¬ M.mem z (g r))) ∧
    (∀ r x, M.mem (degree x) (g r) → ¬ TLe r x) ∧
    AE (fun r => g r ≠ M.empty) ∧ ¬ ∃ K, AE (CoreAt M K g)

/-- Unconditional reduction, recording both open obligations. In
    particular this is not the printed endpoint. -/
theorem counterexample_reduction (M : Model.{u}) (bad : ¬ IU863.Printed M) :
    AD M ∧ ∃ f : Real M → M.obj, DMap f ∧ DegreeValued f ∧ Push f ∧
      (MovingObstruction f ∨ FiniteObstruction f) := by
  have ad : AD M := Classical.byContradiction (fun h => bad (fun a => (h a).elim))
  refine ⟨ad,?_⟩
  apply Classical.byContradiction
  intro no
  apply bad
  intro _ f hf ht hp
  have move (R) (u : OffGraph f R ∨ ∃ b, Restricted f b R) : Stable M R := by
    apply Classical.byContradiction
    exact fun h => no ⟨f,hf,ht,hp,.inl ⟨R,u,pointwise ad R,h⟩⟩
  obtain ⟨G,off⟩ := off_graph_exists hf
  have pos := off_graph_full ht hp off
  have hits := (pair_test_reduction ht hp (move G (.inl off))).mpr pos
  obtain ⟨a,ha⟩ := off_graph_failure hf off hits
  refine ⟨a,fun b hb => ?_⟩
  have above : ∀ x, TLe b x → Failure f x := fun x hx => ha x (hb.trans hx)
  constructor
  · obtain ⟨R,r⟩ := restricted_exists hf b
    exact restricted_uniform ht hp r (move R (.inr ⟨b,r⟩))
  · rintro c ⟨h,hh,w⟩
    have u : AE (Success f h b c) := w
    exact no ⟨f,hf,ht,hp,.inr ⟨b,c,trim f h b c,trim_dmap hf hh b c,
      trim_finite f h b c,fun _ _ => trim_mem,fun _ _ _ => determines hf,
      trim_atomless hf h b c,trim_failure above h c,trim_nonempty u,
      selector_excludes_core hf ht hp above hh u⟩⟩

end
end IU863
