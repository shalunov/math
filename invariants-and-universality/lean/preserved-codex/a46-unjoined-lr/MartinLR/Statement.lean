import MartinLR.Fixed

/-! Equivalence of the printed quantifiers with the A.4.3 model interface.
These are comparisons of statements, independent of the hierarchy provider. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Cofinal Above AboveJump cone_cofinal cofinal_cone dichotomy)
noncomputable section
namespace MartinLR
universe u
variable {M : Model.{u}} {F : Real M → M.obj} {H : Real M → Real M → Prop}
set_option maxHeartbeats 2200000

/-- The printed cofinal bound. The same B works for every representative. -/
def PrintedBound (H : Real M → Real M → Prop) (F : Real M → M.obj) :=
  ∀ b, ∃ x, TLe b x ∧ ∃ B, H x B ∧
    ∀ A, F x = degree A → ∀ z, MartinLof B z → MartinLof A z

theorem bound_exact (f : DegreeMap F) : Cofinal (BoundedAt H F) ↔ PrintedBound H F := by
  unfold Cofinal PrintedBound
  exact forall_congr' fun _ => exists_congr fun _ => and_congr Iff.rfl (bound_reps f)

/-- Input and output are degrees in the graph coded by G in the model. -/
def GraphStatement (H : Real M → Real M → Prop) :=
  ∀ G : M.obj, MapsDegrees M G →
    (∃ c, ∀ x, TLe c x → ∀ A, read M G (degree x) = degree A → TLe x A ∧ ¬TLe A x) →
    PrintedBound H (pull M G) →
    ∃ c, ∀ x, TLe c x → ∀ A, read M G (degree x) = degree A → TLe (jump x) A

theorem strict_exact (f : DegreeMap F) : OnCone (Raises F) ↔
    (∃ c, ∀ x, TLe c x → ∀ A, F x = degree A → TLe x A ∧ ¬TLe A x) := by
  constructor
  · intro h
    apply cone_map h
    rintro x ⟨y,e,l,n⟩ A z
    have d := ((degree_eq _ _).mp (e.symm.trans z)).1
    exact ⟨l.trans d,fun r => n (d.trans r)⟩
  intro h
  apply cone_map h
  intro x v
  obtain ⟨a,e⟩ := f.2.1 x
  exact ⟨a,e,v a e⟩

theorem jump_exact (f : DegreeMap F) : OnCone (AboveJump F) ↔
    (∃ c, ∀ x, TLe c x → ∀ A, F x = degree A → TLe (jump x) A) := by
  constructor
  · intro h
    apply cone_map h
    rintro x ⟨y,e,l⟩ A z
    exact l.trans ((degree_eq _ _).mp (e.symm.trans z)).1
  intro h
  apply cone_map h
  intro x v
  obtain ⟨a,e⟩ := f.2.1 x
  exact ⟨a,e,v a e⟩

theorem graph_exact : Statement H ↔ GraphStatement H := by
  constructor
  · intro h G t l b
    have f := pull_degree t
    exact (jump_exact f).mp (h _ f ((strict_exact f).mpr l) ((bound_exact f).mpr b))
  intro h F f l b
  obtain ⟨G,t,rfl⟩ := (degree_graph_iff F).mp f
  exact (jump_exact f).mpr (h G t ((strict_exact f).mp l) ((bound_exact f).mp b))

def WeakStatement (H : Real M → Real M → Prop) :=
  ∀ F : Real M → M.obj, DegreeMap F → OnCone (Above F) → Cofinal (BoundedAt H F) →
    OnCone (fun x => F x = degree x) ∨ OnCone (AboveJump F)

theorem weak_exact (ad : AD M) : Statement H ↔ WeakStatement H := by
  constructor
  · intro h F f a b
    rcases dichotomy ad f a with i|g
    · exact Or.inl i
    exact Or.inr (h F f g b)
  intro h F f g b
  rcases h F f (strict_above g) b with i|z
  · obtain ⟨c,t⟩ := onCone_inter i g
    obtain ⟨e,y,v,_,n⟩ := t c (TLe.refl _)
    exact (n ((degree_eq _ _).mp (v.symm.trans e)).1).elim
  exact z

/-- A counterexample to jump domination must avoid *all* upper oracles
of the indicated kind on one cone, even as representatives vary. -/
def EscapeStatement (H : Real M → Real M → Prop) :=
  ∀ F : Real M → M.obj, DegreeMap F → OnCone (Raises F) → ¬OnCone (AboveJump F) →
    OnCone (fun x => ∀ A, F x = degree A → ∀ B, H x B → ¬LR A B)

theorem escape_exact : Statement H ↔ EscapeStatement H := by
  constructor
  · intro h F f g n
    have q := not_cofinal_iff.mp (fun b : Cofinal (BoundedAt H F) => n (h F f g b))
    exact cone_map q fun _ u A e B p l => u ⟨A,B,e,p,l⟩
  intro h F f g b
  apply Classical.byContradiction
  intro n
  obtain ⟨c,k⟩ := h F f g n
  obtain ⟨x,t,A,B,e,v,l⟩ := b c
  exact k _ t A e B v l

/-- The stronger common-minimum formulation still implies jump domination
by the relative completeness of a random left-c.e. minimum. -/
theorem common_exact (ad : AD M) : Statement H ↔
    ∀ F : Real M → M.obj, DegreeMap F → OnCone (Raises F) → Cofinal (BoundedAt H F) →
    Cofinal (fun x => ∃ m, Minimum x m ∧ MartinLof x m ∧ TLe m (jump x) ∧
      ∀ A, F x = degree A → TLe m A) := by
  constructor
  · exact fun h F f g b => cone_cofinal (common_cone (h F f g b))
  intro h F f g b
  apply (minimum_criterion ad f (strict_above g)).mpr
  apply often_map (h F f g b)
  rintro x ⟨m,v,_,_,d⟩
  obtain ⟨A,e⟩ := f.2.1 x
  exact ⟨A,m,e,v,d A e⟩

end MartinLR
