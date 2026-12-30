import RelaySelectedCoordinatesNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- The relevant predecessor assertion is bounded by the transitive model. -/
private def SelectedPredecessors (M : ZFCModel.{0}) (X W E : M.obj) :=
  ∀ n, M.mem n X → M.mem n W → n = E ∨
    ∃ k, M.mem k X ∧ M.mem k n ∧
      ∀ z, M.mem z X → (M.mem z n ↔ M.mem z k ∨ z = k)

private theorem selected_predecessors_adm (M : ZFCModel.{0}) :
    Emb.Adm M (fun X q => SelectedPredecessors M X (q 0) (q 1)) := by
  have succ := ((Emb.member M 5 3).iff ((Emb.member M 5 4).or (Emb.equal M 5 4))).all 5
  have pred := ((Emb.member M 4 3).and succ).some 4
  refine (((Emb.member M 3 0).imp ((Emb.equal M 3 1).or pred)).all 3).congr ?_
  intro X q
  simp (disch := decide) only [SelectedPredecessors,Function.update_self,Function.update_of_ne]

/-- The embedded omega is omega, and every internal natural is fixed.
Induction uses the definable fixed points of the internal graph. -/
theorem actual_selected_omega_fixed {X Y j : M.obj}
    (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (wx : M.mem M.omega X) :
    M.app j M.omega = M.omega ∧ ∀ n, M.mem n M.omega → M.app j n = n := by
  have ex := tx _ wx _ M.laws.infinity.1.1
  have base : M.app j M.empty = M.empty := by
    have empty : ∀ z, M.mem z Y → ¬ M.mem z (M.app j M.empty) :=
      (el.transfer3 ((Emb.member M 3 0).neg.all 3) ex ex ex).mp
        (fun z _ => M.laws.empty_spec z)
    exact M.laws.ext _ _ fun z =>
      ⟨fun ze => (empty _ (ty _ (el.1.2 _ ex).1 _ ze) ze).elim,
       fun ze => (M.laws.empty_spec z ze).elim⟩
  constructor
  · have sub := el.ordinal_sub_image tx ty wx M.omega_ord
    rcases ord_compare M.omega_ord (el.map_ordinal ty wx M.omega_ord) with back|strict
    · exact M.laws.ext _ _ fun z => ⟨back z,sub z⟩
    have src : SelectedPredecessors M X M.omega M.empty := by
      intro n _ nw
      rcases M.pred n nw with zero|⟨k,kw,rfl⟩
      · exact .inl zero
      · exact .inr ⟨k,tx _ wx _ kw,(M.mem_succ k k).mpr (.inr rfl),
          fun z _ => M.mem_succ k z⟩
    have dst : SelectedPredecessors M Y (M.app j M.omega) (M.app j M.empty) :=
      (el.transfer3 (selected_predecessors_adm M) wx ex ex).mp src
    have wy := ty _ (el.1.2 _ wx).1 _ strict
    rcases dst _ wy strict with zero|⟨k,_,kw,last⟩
    · exact (nonempty_set M.laws.infinity.1.1 (zero.trans base)).elim
    · have sw := M.laws.infinity.1.2 _ kw
      have loop := (M.mem_succ k (M.succ k)).mpr ((last _ (ty _ wy _ sw)).mp sw)
      exact (IU16410.not_self M _ loop).elim
  · have fixed : ∀ n, M.mem n M.omega → M.atPair j n n := by
      refine M.induct (M.env j) (fun q => M.atPair (q 1) (q 0) (q 0)) (by sets16410) ?_ ?_
      · have g := (el.1.2 _ ex).2
        rw [base] at g
        exact g
      · intro n nw edge
        have nx := tx _ wx _ nw
        have sx := tx _ wx _ (M.laws.infinity.1.2 _ nw)
        have moved : ∀ z, M.mem z Y →
            (M.mem z (M.app j (M.succ n)) ↔ M.mem z (M.app j n) ∨ z = M.app j n) :=
          (el.transfer3 (((Emb.member M 3 0).iff
            ((Emb.member M 3 1).or (Emb.equal M 3 1))).all 3) sx nx nx).mp
              (fun z _ => M.mem_succ n z)
        have same : M.app j n = n := map_at el.1 edge
        have ny := (el.1.2 _ nx).1
        rw [same] at moved ny
        have eq : M.app j (M.succ n) = M.succ n := by
          apply M.laws.ext
          intro z
          rw [M.mem_succ]
          constructor
          · exact fun zs => (moved _ (ty _ (el.1.2 _ sx).1 _ zs)).mp zs
          · intro hz
            have zy : M.mem z Y := hz.elim (ty _ ny _) (fun e => e.symm ▸ ny)
            exact (moved _ zy).mpr hz
        have g := (el.1.2 _ sx).2
        rw [eq] at g
        exact g
    exact fun _ nw => map_at el.1 (fixed _ nw)

end IU13B2.Dyadic.InternalTree.Loom.RankSets
