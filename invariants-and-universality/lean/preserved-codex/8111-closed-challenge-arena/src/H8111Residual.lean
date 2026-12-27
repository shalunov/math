import H8111Prefix

/-! A residual is the full-history copy of the continuation game, with the stem forced. Its paths have exactly the prescribed prefix. -/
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


structure Pruned (T : Tree M) (R : M.obj) : Prop where
  sub : M.sub R T.nodes
  root : M.mem M.empty R
  closed : ∀ f, M.mem f R → ∀ n, n ≤ depth T f → M.mem (cut f n) R
  nextMove : ∀ f, M.mem f R → ∃ x, M.mem x T.alphabet ∧ M.mem (snoc f (depth T f) x) R

theorem prunedD (T : Tree M) (w : V C a) : D C (fun t => Pruned T (a t)) := by
  let P := fun R : M.obj => M.sub R T.nodes ∧ M.mem M.empty R ∧
    (∀ f, M.mem f R → ∀ n, n ≤ depth T f → M.mem (cut f n) R) ∧
    ∀ f, M.mem f R → ∃ x, M.mem x T.alphabet ∧ M.mem (snoc f (depth T f) x) R
  have d : D C (fun z => P (a z)) := by
    apply D.and (Reach.subD w (V.const _))
    apply D.and ((V.const _).mem w)
    let f := V.last C
    let n := Num.norm (V.last C.up)
    let x := V.last C.up
    apply D.and
    · apply D.all; apply D.imp (f.mem w.up); apply D.allN
      exact (n.le (depthD T f.up)).imp ((cutD f.up n).mem w.up.up)
    apply D.all; apply D.imp (f.mem w.up); apply D.ex
    exact (x.mem (V.const _)).and ((snocD f.up (depthD T f.up) x).mem w.up.up)
  exact d.congr fun _ => ⟨fun ⟨s,r,c,p⟩ => ⟨s,r,c,p⟩,
    fun h => ⟨h.sub,h.root,h.closed,h.nextMove⟩⟩

theorem full_pruned (T : Tree M) : Pruned T T.nodes :=
  ⟨fun _ e => e,T.root,T.closed,T.pruned⟩

def Pruned.tree (r : Pruned T R) : Tree M :=
  ⟨T.alphabet,R,fun f a => T.finite f (r.sub _ a),r.root,r.closed,r.nextMove⟩

theorem res_self (v : M.mem f R) (r : Pruned T R) : M.mem f (residual T R f) :=
  (mem_res _ _ _ _).mpr ⟨v,.inl (same (r.sub _ v))⟩

theorem Pruned.res (r : Pruned T R) (v : M.mem f R) :
    Pruned T (residual T R f) := by
  have a := r.sub _ v
  refine ⟨fun _ u => r.sub _ (res_sub _ _ _ _ u),
    (mem_res _ _ _ _).mpr ⟨r.root,.inr (bottom T f)⟩,?_,?_⟩
  · intro g w n l
    obtain ⟨u,e⟩ := (mem_res _ _ _ _).mp w
    have b := r.sub _ u
    refine (mem_res _ _ _ _).mpr ⟨r.closed _ u _ l,?_⟩
    exact e.elim (fun h => linear h (initial b l) b)
      (fun h => .inr ((initial b l).transitive h a))
  intro g w
  obtain ⟨u,e⟩ := (mem_res _ _ _ _).mp w
  have b := r.sub _ u
  by_cases t : Below T f g
  · obtain ⟨x,o,h⟩ := r.nextMove _ u
    exact ⟨x,o,(mem_res _ _ _ _).mpr ⟨h,.inl (t.transitive (child b o) (r.sub _ h))⟩⟩
  have d := e.resolve_left t
  have l : depth T g < depth T f :=
    (split_lt _ _).resolve_right (fun j => t (common (same a) d a j))
  have c := Sle.mpr l
  have h := (finite_node (T:=T) a).split (sub_of_le c)
  rw [d.2] at h
  refine ⟨_,(finite_node (T:=T) a).2 _ l,?_⟩
  rw [← h]
  exact (mem_res _ _ _ _).mpr ⟨r.closed _ v _ c,.inr (initial a c)⟩

def Body (T : Tree M) (R p : M.obj) :=
  Path T p ∧ ∀ n : N M, M.mem (cut p n) R

theorem bodyD (T : Tree M) (w : V C a) (v : V C b) :
    D C (fun t => Body T (a t) (b t)) := by
  apply D.and (pathD T v); apply D.allN
  exact (cutD v.up (Num.norm (V.last C))).mem w.up

theorem Pruned.path_iff (r : Pruned T R) (p : M.obj) : Path r.tree p ↔ Body T R p :=
  ⟨fun e => ⟨⟨e.1,fun n => r.sub _ (e.2 n)⟩,e.2⟩,fun e => ⟨e.1.1,e.2⟩⟩

theorem Pruned.branch (r : Pruned T R) (ac : Brief824.Relative.choice M.toSets) :
    ∃ p, Body T R p := by
  obtain ⟨_,a⟩ := strategies_exist r.tree ac True
  obtain ⟨_,b⟩ := strategies_exist r.tree ac False
  exact ⟨_,(r.path_iff _).mp (outcome_play a b).1⟩

theorem path_order (v : Path T p) (t : n ≤ m) :
    Below T (cut p n) (cut p m) := by
  rw [Below,v.depth_eq,v.depth_eq,v.1.cut_cut (down _) t]
  exact ⟨t,rfl⟩

theorem body_res (v0 : M.mem f T.nodes) (R p : M.obj) :
    Body T (residual T R f) p ↔ Body T R p ∧ cut p (depth T f) = f := by
  constructor
  · rintro ⟨v,c⟩
    refine ⟨⟨v,fun n => res_sub _ _ _ _ (c n)⟩,?_⟩
    rcases ((mem_res _ _ _ _).mp (c (depth T f))).2 with w|w
    · have h := w.2
      rwa [v.1.cut_cut (down _) (refl _)] at h
    have h := w.2
    rw [v.depth_eq,(finite_node (T:=T) v0).cut_self] at h
    exact h.symm
  rintro ⟨⟨v,c⟩,w⟩
  refine ⟨v,fun n => (mem_res _ _ _ _).mpr ⟨c n,?_⟩⟩
  have e : Comparable T (cut p (depth T f)) (cut p n) :=
    (total _ _).elim (fun l => .inl (path_order v l))
      (fun l => .inr (path_order v (le_of_lt l)))
  rwa [w] at e

end IU8111DC.TreeGame.Challenge
