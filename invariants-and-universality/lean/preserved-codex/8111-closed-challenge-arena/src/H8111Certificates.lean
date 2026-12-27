import H8111Fixing

/-! Readback of the residual-game and witness-prefix interpretations in the original coordinate system. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {A B X Y Z U R Q H f g h p s x y z : M.obj} {n m k l : N M}


theorem residual_move (r : Pruned T R) (v : M.mem g (residual T R f))
    (b : Below T f g) (a : M.mem x T.alphabet) :
    M.mem (snoc g (depth T g) x) (residual T R f) ↔
      M.mem (snoc g (depth T g) x) R := by
  have u := r.sub _ (res_sub _ _ _ _ v)
  refine ⟨fun t => res_sub _ _ _ _ t,fun t => ?_⟩
  exact (mem_res _ _ _ _).mpr ⟨t,.inl (b.transitive (child u a) (r.sub _ t))⟩

theorem local_turns (q : Second T f R Q) (v : M.mem g Q) (b : Below T f g) :
    ∃ i : N M, depth T g = plus (depth T f) i ∧
      (∀ j, depth T g = plus (depth T f) j → j = i) ∧
      (∃ x, M.mem x T.alphabet ∧ M.mem (snoc g (depth T g) x) Q) ∧
      (Turn True i → ∀ x, M.mem x T.alphabet →
        (M.mem (snoc g (depth T g) x) Q ↔ M.mem (snoc g (depth T g) x) R)) := by
  obtain ⟨i,e⟩ := IU821FO.apart b.1
  exact ⟨i,e,fun _ t => cancel (t.symm.trans e),q.1.nextMove _ v,
    fun u _ a => second_opponent q v b e u a⟩

theorem cylinder (v : M.mem g T.nodes) (p : M.obj) :
    Body T (residual T T.nodes g) p ↔ Path T p ∧ cut p (depth T g) = g := by
  rw [body_res v]
  exact and_congr ⟨And.left,fun h => ⟨h,h.2⟩⟩ Iff.rfl

theorem failure_exact (r : Pruned T R) :
    Failure T U R f Q ↔
      (∀ p, Body T Q p → ¬ M.mem p U) ∧
      ∃ g, M.mem g (residual T R f) ∧ Below T f g ∧ Q = residual T T.nodes g := by
  constructor
  · intro a
    refine ⟨fun _ v => failure_misses r a v,?_⟩
    obtain ⟨g,v,d,_,t⟩ := a
    exact ⟨g,(mem_res _ _ _ _).mpr ⟨v,.inl d⟩,d,t⟩
  rintro ⟨h,g,v,d,rfl⟩
  have e := res_sub _ _ _ _ v
  exact ⟨g,e,d,fun p l j => h p ((cylinder (r.sub _ e) p).mpr ⟨l,j⟩),rfl⟩

theorem bad_iff_failure (c : ClosedPayoff T U) (ac : Brief824.Relative.choice M.toSets)
    (r : Pruned T R) (v : M.mem f R) :
    (∃ p, Body T (residual T R f) p ∧ ¬ M.mem p U) ↔ ∃ Q, Failure T U R f Q := by
  constructor
  · rintro ⟨_,a,t⟩
    exact failure_of_bad c a (r.sub _ v) t
  rintro ⟨_,g,a,b,t,_⟩
  obtain ⟨p,d⟩ := (r.res a).branch ac
  obtain ⟨e,h⟩ := (body_res (r.sub _ a) _ _).mp d
  have j : cut p (depth T f) = f := by
    rw [← d.1.1.cut_cut (down _) b.1,h,b.2]
  exact ⟨_,(body_res (r.sub _ v) _ _).mpr ⟨e,j⟩,t p d.1 h⟩

theorem success_if_safe (r : Pruned T R) (v : M.mem f R)
    (h : ¬ ∃ p, Body T (residual T R f) p ∧ ¬ M.mem p U) :
    Success T U R f (residual T R f) :=
  ⟨full_second r v,fun p t => not_not.mp fun b => h ⟨p,t,b⟩⟩

end IU8111DC.TreeGame.Challenge
