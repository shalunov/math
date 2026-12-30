import IU13BMountLists
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {P D H K X B φ σ j Λ F A κ : M.obj}

/-- Close under the given finite Skolem operations and countable
sequences. Both arities and rows belong to the same interpretation. -/
def Holds (M : ZFCModel.{0}) (P D K H : M.obj) :=
  M.sub D H ∧
  (∀ s, M.Map s M.omega H → M.mem s P → M.mem s H) ∧
  ∀ n, M.mem n M.omega → ∀ s, M.Map s n H →
    ∀ y, M.mem y P → M.atPair K s y → M.mem y H

structure Shell (M : ZFCModel.{0}) (P D K H : M.obj) : Prop where
  below : M.sub H P
  closed : Holds M P D K H
  least : ∀ U, M.sub U P → Holds M P D K U → M.sub H U

theorem generated (M : ZFCModel.{0}) (P D K : M.obj) (d : M.sub D P) :
    ∃ H, Shell M P D K H := by
  obtain ⟨H,h⟩ := M.cut P (push P (push D (push K (M.env M.omega))))
    (fun v => ∀ U, M.sub U (v 1) →
      (M.sub (v 2) U ∧ (∀ s, M.Map s (v 4) U → M.mem s (v 1) → M.mem s U) ∧
        ∀ n, M.mem n (v 4) → ∀ s, M.Map s n U → ∀ y, M.mem y (v 1) →
          M.atPair (v 3) s y → M.mem y U) → M.mem (v 0) U) (by sets16410)
  change ∀ x, M.mem x H ↔ M.mem x P ∧ ∀ U, M.sub U P → Holds M P D K U → M.mem x U at h
  have l U (u : M.sub U P) (r : Holds M P D K U) : M.sub H U :=
    fun _ x => ((h _).mp x).2 U u r
  have up n s (m : M.Map s n H) U (u : M.sub U P) (r : Holds M P D K U) : M.Map s n U :=
    ⟨m.1,fun _ i => ⟨l _ u r _ (m.2 _ i).1,(m.2 _ i).2⟩⟩
  exact ⟨H,fun _ x => ((h _).mp x).1,⟨fun _ x =>
    (h _).mpr ⟨d _ x,fun _ _ r => r.1 _ x⟩,
    fun s m p => (h _).mpr ⟨p,fun U u r => r.2.1 s (up _ _ m U u r) p⟩,
    fun n nw s m y p a => (h _).mpr ⟨p,fun U u r => r.2.2 n nw s (up _ _ m U u r) y p a⟩⟩,l⟩

theorem marked_shell (K : M.obj) (d : M.sub B P) (p : M.mem φ P) (s : M.mem σ P) :
    ∃ H, Shell M P (M.adjoin (M.adjoin B φ) σ) K H ∧ M.sub B H ∧ M.mem φ H ∧ M.mem σ H := by
  obtain ⟨H,h⟩ := generated M P (M.adjoin (M.adjoin B φ) σ) K (by
    intro x m
    rcases (M.adjoin_iff _ _ _).mp m with z | rfl
    · rcases (M.adjoin_iff _ _ _).mp z with a | rfl
      · exact d _ a
      exact p
    exact s)
  have a : M.sub (M.adjoin B φ) H := fun _ m => h.closed.1 _ ((M.adjoin_iff _ _ _).mpr (.inl m))
  exact ⟨H,h,fun _ m => a _ ((M.adjoin_iff _ _ _).mpr (.inl m)),
    a _ ((M.adjoin_iff _ _ _).mpr (.inr rfl)),h.closed.1 _ ((M.adjoin_iff _ _ _).mpr (.inr rfl))⟩

theorem Shell.lists (h : Shell M P D K H) (l : HasLists M P P) : HasLists M H H :=
  fun _ m => h.closed.2.1 _ m (all_lists_below l h.below _ m)

theorem Shell.collapse_stock (h : Shell M P D K H) (l : HasLists M P P)
    (e : Elementary M X P j) (r : RangeOf M j X H) (tx : M.isTrans X)
    (p : Local M P) (b : Bounds M P) (bt : M.isTrans B) (bw : M.mem M.omega B)
    (s : SourceClosed M B) (bd : M.sub B D) :
    Stage M X ∧ Bounds M X ∧ HasLists M X X ∧ ∀ i, M.mem i B → M.app j i = i := by
  obtain ⟨u,v⟩ := hull_stage e tx p bt bw s (fun _ z => (r _).mp (h.closed.1 _ (bd _ z)))
  exact ⟨u,(bounds_transfer e tx p.trans u.nat).mpr b,
    pull_list e u.toFiniteCore p.trans (fun _ m => v _ (bt _ bw _ m)) r (h.lists l),v⟩

end IU13B1.Neeman
