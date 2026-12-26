import IU13BTrace
import IU13BMaster
import IU13BFree
import IU13BKhezeli

/-! Scoped one-step endpoint. The generic, poset and names use the public
IUActualGroundForcing types. All ambient traces below are local consequences.
There is no axiom for determinacy, reflection or consistency transfer. -/
namespace IU13B.Internal
open IUActualGroundForcing IU13B.First.Ground ZFSet

variable {M : Z} {P : InternalForcing M}
  {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
  {e : Stem ↪ ℕ} {hc : carrier e (stock A B U V) ∈ M}
  {ho : order e (stock A B U V) ∈ M} {G : Set (poset e P hc ho).Conditions}

/-- Exactly the same real parameter for all conditions, old inputs,
continuous pieces, Cantor tests and real-line traces at this stage. -/
theorem one_step (H : ModelsCuts M) (L : ModelsSeparation M)
    (hg : Generic (poset e P hc ho) G) :
    Generic P (project P (liftFilter G)) ∧
    (∀ z : Z, z ⊆ omegaSet → (z ∈ extension P (project P (liftFilter G)) ↔ z ∈ M)) ∧
    ∃ w : C, let r := streamEquiv.symm w
             (∀ p : R, ∀ hp : p ∈ (stock A B U V).pool, ∀ c : C, p.Codes (codeEquiv.symm c) →
                ((⟨code e p,in_carrier e hp⟩ : (poset e P hc ho).Conditions) ∈ G ↔
                  Reads (codeEquiv.symm c) r)) ∧
             (∀ x y, pair (tape x) (tape y) ∈ sUnion (filterSet P (project P (liftFilter G))) ↔
                tape x ∈ M ∧ g r x = y) ∧
             (∀ x, E x → g r x = fun _ => false) ∧
             (∀ x, tape x ∈ M → tape (g r x) ∈ M ∧ ∃ j, x ∈ K r j ∧ h r j x = g r x) ∧
             (∀ D : Set (C × C),
                (∀ v : C → C, Continuous v → MeasurableSet {x | (x, v x) ∈ D}) →
                ∃ T : Set C, MeasurableSet T ∧ ∀ x, tape x ∈ M → (x ∈ T ↔ (x,g r x) ∈ D)) ∧
             (∀ D : Set (ℝ × ℝ),
                (∀ v : ℝ → ℝ, Continuous v → MeasurableSet {x | (x, v x) ∈ D}) →
                ∀ n, ∃ T : Set C, MeasurableSet T ∧ ∀ x, tape x ∈ M →
                  (x ∈ T ↔ (x,g r x) ∈ Line.realPull D n)) := by
  have hg' := project_generic H hg
  have f := generic_meets B H U.omega_mem hg
  obtain ⟨u,_⟩ := hg'.nonempty
  have old (x : C) (hx : tape x ∈ M) : (stock A B U V).Old x :=
    (old_iff P A B U V u x).mp hx
  refine ⟨hg',fun _ hz => no_new_real P A B U L hg' hz,streamEquiv f.stream,?_⟩
  dsimp only
  rw [streamEquiv.symm_apply_apply]
  refine ⟨?_,projected_graph H hg,f.fixed,?_,?_,?_⟩
  · intro p hp c k
    rw [k.reads,← f.member_iff hp]
    exact ⟨fun h => ⟨hp,h⟩,fun ⟨_,h⟩ => h⟩
  · intro x hx
    obtain ⟨p,hp,he⟩ := (f.union_graph x (g f.stream x)).mpr ⟨old x hx,rfl⟩
    exact ⟨(old_pair P ⟨graph p.a,f.old hp⟩ (mem_graph.mpr he)).2, f.cover (old x hx)⟩
  · intro D hd
    obtain ⟨T,hT,k⟩ := f.cantor_trace D hd
    exact ⟨T,hT,fun x hx => k _ (old x hx)⟩
  · intro D hd n
    obtain ⟨T,hT,k⟩ := f.line_trace D hd n
    exact ⟨T,hT,fun x hx => k _ (old x hx)⟩

/-- For any starting triple in the given countable ground the generic
assumption of one_step is realizable, even below that triple. -/
theorem triple_generic_through [Countable ↥M] (p : R) (hp : p ∈ (stock A B U V).pool)
    (hc : carrier e (stock A B U V) ∈ M) (ho : order e (stock A B U V) ∈ M) :
    ∃ G : Set (poset e P hc ho).Conditions, Generic (poset e P hc ho) G ∧
      (⟨code e p,in_carrier e hp⟩ : (poset e P hc ho).Conditions) ∈ G := generic_through _

end IU13B.Internal
