import IU891Positions

/-! Checked portion of necessity in ordered matching, inv:t:mixed.
The output projection and the projection of a random/category pair agree
on the very same target outcome. The order obstruction applies on the
whole active domain, independently of the one-oracle alternative. -/
open IU16410 IU823FO IU881 Classical
noncomputable section
namespace IU891
universe u
variable {M : Model.{u}} {X U S P W I A Y V J B G F : M.obj}
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

theorem active_exact (s : SourceMarginal M X U S P W I A) (F G J j : M.obj) :
    M.mem j (active M U S I F G J) ↔
      M.mem j J ∧ ∃ i, M.mem i I ∧ Supplies M U S i F (read M G j) := by
  rw [active_spec]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n.v,h⟩
  · rintro ⟨i,hi,e⟩
    have hn : M.mem i M.omega := by
      rcases s.parameters.1 with h|h
      · exact h ▸ hi
      · exact Slots.nat_sub (⟨I,h⟩ : N M) i hi
    exact ⟨⟨i,hn⟩,hi,e⟩

def OrderConstraint (M : Model.{u}) (U S P I F G J Y V : M.obj) :=
  ∀ j, M.mem j (active M U S I F G J) →
    ∀ T K c k, TargetMarginal M Y V T K c → M.mem k K →
      (∀ y, M.mem y Y → read M (read M G j) y = read M (first M (read M T y)) k) →
        ¬ Earlier M U S P F T

theorem computed_order (r : Realizes M X U Y V F)
    (s : SourceMarginal M X U S P W I A) (G J : M.obj) :
    OrderConstraint M U S P I F G J Y V := by
  intro j hj T K c k t hk eq
  obtain ⟨_,i,hi,B,hB,g⟩ := (active_exact s _ _ _ _).mp hj
  apply no_first_inversion r s t hi hk
  refine ⟨B,hB,fun x hx => ?_⟩
  have h := g x hx
  have z := (M.power_spec _ _).mp (r.source.1 _ hB) _ hx
  unfold ComputesAt
  rw [← eq _ (r.graph.2 _ z)]
  exact h

/-- Per-block constraints inside the same outcome and membership model.
There is no assertion here that every output uses a random block. -/
theorem same_outcome_constraints (ad : AD M) (r : Realizes M X U Y V F)
    (s : SourceMarginal M X U S P W I A) (t : Outputs M Y V J B G) :
    OrderConstraint M U S P I F G J Y V ∧
    (Correct M U S I A F J B G ∨ ∃ j, M.mem j J ∧ Escape (param M B j)) :=
  ⟨computed_order r s G J,allocation_or_escape ad r s t⟩

end IU891
