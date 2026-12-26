import CERecovery
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

/-- §3.2.1, internal direction on a single specified copy. Each tag
contains a map index, its model arity and a shape. The common target
can be arbitrary because the only tests on answer values are equality. -/
def Forward (M : Model.{u}) (T u F e : M.obj) :=
  ∃ Q J G P, System M T u Q J G P ∧
    (∀ i : Tag M T u, Small M (kern M Q i)) ∧
    (∀ i j : Tag M T u, ∃ A, Small M A ∧ ∀ r, M.mem r A ↔ allowed M P i j r) ∧
    (∀ (i j : Tag M T u) w v, Presents i.X w → Presents j.X v →
      (agrees M e (field M F i) (field M F j) i.X.n.v j.X.n.v w v ↔
       OriginalRule M G P i j w v)) ∧
    (∀ (i : Tag M T u) w, Presents i.X w → ∀ a, M.mem a (kern M Q i) →
      ∃ d, M.mem d i.X.car ∧ ∀ z : Real M,
        (M.atPair (kern M J i) (M.ordered a (read M (kern M G i) (col M i.X.n.v w z.v))) a ↔
         ∀ k, M.mem k d → M.mem z.v (read M w k))) ∧
    (∀ (i : Tag M T u) x y, M.mem x (kern M Q i) → M.mem y (kern M Q i) →
      (x = y ↔ ∀ a, M.mem a (kern M Q i) →
        (M.atPair (kern M J i) (M.ordered a x) a ↔ M.atPair (kern M J i) (M.ordered a y) a)))

def Converse (M : Model.{u}) (T u e : M.obj) :=
  ∀ Q J G P, System M T u Q J G P →
    ∃ F Y, ∀ (i j : Tag M T u) w v, Presents i.X w → Presents j.X v →
      M.mem (ans M e (field M F i) i.X.n.v w) Y ∧
      (agrees M e (field M F i) (field M F j) i.X.n.v j.X.n.v w v ↔
       OriginalRule M G P i j w v)

/-- The space depends on arity alone. Its elements are sets of joint
shapes, not codes of the (possibly very large) answer sets. -/
def FiniteRules (M : Model.{u}) (T u F e : M.obj) :=
  (∀ n : N M, Small M (ruleSpace M n.v)) ∧
  ∀ i, M.mem i T →
    let n := (ar M u i).v
    let f := read M F i
    M.mem (ruleCode M n e f) (ruleSpace M n) ∧
    ∀ w v, Tuple M n w → Tuple M n v →
      (agrees M e f f n n w v ↔ M.mem (joint M n n w v) (ruleCode M n e f))

/-- Independent of AD once the Boolean tests are constant on joint shape.
No ambient analysis or countability hypothesis occurs in this implication. -/
theorem from_coherent {T u F e : M.obj} (p : Copy M e) (h : Coherent M T u e F) :
    Forward M T u F e ∧ Converse M T u e ∧ FiniteRules M T u F e := by
  have b := buildBook h
  have s := b.system
  refine ⟨⟨_,_,_,_,s,fun i => (s.quotient i).finite,s.finite,?_,?_,?_⟩,?_,?_⟩
  · intro i j w v l t
    exact (formula h l t).trans (b.original l t).symm
  · exact fun i _ l _ t => s.principal i l t
  · exact fun i _ _ hx hy => s.distinguish i hx hy
  · exact fun _ _ _ _ S => S.realize (fun _ _ => lift_full p.maps _ _) p.preserves
  · exact ⟨rules_finite,fun i hi => rules_exact _ _ _ (h i i hi hi)⟩

def Conclusion (M : Model.{u}) :=
  ∀ T r, Well M T r → ∀ u F, ∃ e, Copy M e ∧
    Forward M T u F e ∧ Converse M T u e ∧ FiniteRules M T u F e

/-- The open binding is the positive-arity distinct-input binary fragment
of §3.1.1 on a single copy. Nothing about kernels or equality classification
is required from its producer. -/
theorem eqcanon_internal_of_ordinal_projection (M : Model.{u})
    (source : AD M → OrdinalProjection M) : AD M → Conclusion M := by
  intro ad T r h u F
  obtain ⟨e,p,k⟩ := common_copy (source ad) h u F
  exact ⟨e,p,from_coherent p k⟩

end CE321
