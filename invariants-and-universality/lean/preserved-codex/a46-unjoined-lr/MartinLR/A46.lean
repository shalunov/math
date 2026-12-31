import MartinLR.NoReported
import MartinLR.PositiveRanks
import MartinLR.RealMap

/-!
The cofinal unjoined LR criterion and its ordering obstruction.
The order used in selection is fixed on a cone. The degree map itself
only satisfies ordinary invariance in the original model.
-/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Above AboveJump Cofinal Shared cone_cofinal)
noncomputable section
namespace MartinLR
open Classical Computes Hyp
universe u
variable {M : Model.{u}} {F : Real M → M.obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500

namespace A46
open MartinLR.Transfer.Reports.Selection (no_reported)

/-- Theorem A.4.6. The HYP comparison is on the whole output. -/
theorem unjoined_lr (ad : AD M) (dc : DC M) (d : DegreeMap F)
    (g : OnCone (Raises F)) (b : Cofinal (BoundedAt HYP F)) :
    OnCone (AboveJump F) := by
  apply Classical.byContradiction
  intro n
  obtain ⟨K,k,p,q⟩ := Space.reports ad dc d g b n
  exact no_reported ad dc d g p k q

theorem statement (M : Model.{u}) (ad : AD M) (dc : DC M) :
    Statement (M:=M) HYP :=
  fun _ d g b => unjoined_lr ad dc d g b

/-- The graph formulation uses the internal function on degrees.
The upper oracle at an input works for every output representative. -/
theorem graph (M : Model.{u}) (ad : AD M) (dc : DC M) :
    GraphStatement (M:=M) HYP :=
  graph_exact.mp (statement M ad dc)

theorem printed (ad : AD M) (dc : DC M) {G : M.obj} (d : MapsDegrees M G)
    (g : ∃ c, ∀ x, TLe c x → ∀ A, read M G (degree x) = degree A → TLe x A ∧ ¬TLe A x)
    (b : ∀ c, ∃ x, TLe c x ∧ ∃ B, HYP x B ∧
      ∀ A, read M G (degree x) = degree A → ∀ z, MartinLof B z → MartinLof A z) :
    ∃ c, ∀ x, TLe c x → ∀ A, read M G (degree x) = degree A → TLe (jump x) A :=
  graph M ad dc G d g b

/-- Specialization when an actual real-valued lift is supplied. -/
theorem real_map (ad : AD M) (dc : DC M) {f : Real M → Real M}
    (r : Field (fun x => (f x).v))
    (i : ∀ x y, degree x = degree y → degree (f x) = degree (f y))
    (g : OnCone (fun x => TLe x (f x) ∧ ¬TLe (f x) x))
    (b : ∀ c, ∃ x, TLe c x ∧ ∃ B, HYP x B ∧
      ∀ z, MartinLof B z → MartinLof (f x) z) :
    OnCone (fun x => TLe (jump x) (f x)) :=
  lift_jump.mp (unjoined_lr ad dc (lift_map r i) (lift_strict.mpr g)
    ((lift_bound (H:=HYP)).mpr b))

theorem common (ad : AD M) (dc : DC M) (d : DegreeMap F)
    (g : OnCone (Raises F)) (b : Cofinal (BoundedAt HYP F)) :
    OnCone (AboveJump F) ∧ Cofinal (Shared F) := by
  have p := unjoined_lr ad dc d g b
  exact ⟨p,common_cofinal p⟩

/-- The same first minimum works for every representative on the cone. -/
theorem minimum (ad : AD M) (dc : DC M) (d : DegreeMap F)
    (g : OnCone (Raises F)) (b : Cofinal (BoundedAt HYP F)) :
    OnCone (fun x => ∃ m, Minimum x m ∧ MartinLof x m ∧ TLe m (jump x) ∧
      ∀ A, F x = degree A → TLe m A) :=
  common_cone (unjoined_lr ad dc d g b)

theorem weak (ad : AD M) (dc : DC M) (d : DegreeMap F)
    (a : OnCone (Above F)) (b : Cofinal (BoundedAt HYP F)) :
    OnCone (fun x => F x = degree x) ∨ OnCone (AboveJump F) :=
  (weak_exact ad).mp (statement M ad dc) F d a b

theorem escape (ad : AD M) (dc : DC M) (d : DegreeMap F)
    (g : OnCone (Raises F)) (n : ¬ OnCone (AboveJump F)) :
    OnCone (fun x => ∀ A, F x = degree A → ∀ B, HYP x B → ¬ LR A B) :=
  escape_exact.mp (statement M ad dc) F d g n

/-- The separate ordering impossibility needs no LR bound on F. -/
theorem no_orderings (ad : AD M) (dc : DC M) (d : DegreeMap F)
    (a : OnCone (Above F)) (p : OnCone (Preserves F)) :
    OnCone (fun x => ¬ RankedAt HypOrder F x) := by
  apply not_cofinal_iff.mp
  intro q
  obtain ⟨g,K,k,c⟩ := reports_of_ranks ad dc d a p q
  exact no_reported ad dc d g p k c

/-- Comparison on a single random joined with x is ruled out at the
same level of generality. -/
theorem no_joined_stream (ad : AD M) (dc : DC M) (d : DegreeMap F)
    (a : OnCone (Above F)) (p : OnCone (Preserves F)) :
    OnCone (fun x => ∀ A, F x = degree A → ∀ r, TLe r A → MartinLof x r →
      ∀ B, HYP x B → ¬LR (join x r) B) := by
  have h : ¬Cofinal (fun x => ∃ B, HYP x B ∧ JoinedStream F x B) :=
    fun c => (not_cofinal_iff.mpr (no_orderings ad dc d a p)) (stream_to_ranks ad d c)
  exact cone_map (not_cofinal_iff.mp h) fun _ q A e r l v B u t => q ⟨B,u,A,r,e,l,v,t⟩

/-- The printed minimum and positive-index versions. It suffices that
one representative preserves the fixed minimum at each input. -/
theorem printed_impossibility (ad : AD M) (dc : DC M) (d : DegreeMap F)
    (h : OnCone (fun x => ∃ A m, F x = degree A ∧ TLe x A ∧
      Minimum x m ∧ MartinLof A m)) :
    OnCone (fun x => ∀ A, F x = degree A → ∀ r, MartinLof x r → TLe r A →
      ∀ B, HYP x B → ¬Weighted.PositiveRanked x B r ∧ ¬LR (join x r) B) := by
  have a : OnCone (Above F) := by
    apply cone_map h
    rintro x ⟨A,m,e,l,_⟩
    exact ⟨A,e,l⟩
  have p : OnCone (Preserves F) := by
    apply cone_map h
    rintro x ⟨A,m,e,_,v,q⟩ Y t n z
    rw [z.unique v]
    exact random_down ((degree_eq Y A).mp (t.symm.trans e)).1 q
  apply cone_map (onCone_inter (no_orderings ad dc d a p) (no_joined_stream ad dc d a p))
  rintro x ⟨z,w⟩ A e r q l B u
  exact ⟨fun y => z ⟨A,r,e,l,q,B,u,Weighted.positive_iff.mp y⟩,w A e r l q B u⟩

end A46
end MartinLR
