import P8111Region

/-! Forced stem prefixes, then precisely the safe children of the announced tree. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Positive
universe u
variable {M : Model.{u}}
open Classical Reachability
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H J P Q R U W X a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


structure Ready (T : Tree M) (P : M.obj) (k : N M) (Q b B F X G : M.obj) : Prop where
  region : Region T P Q B F X G
  stem : M.mem b Q
  length : depth T b = finish k
  safe : Clear T k X b

theorem Ready.sub (_r : Ready T P k Q b B F X G) :
    M.sub (defense T k Q b X) Q :=
  fun _ v => res_sub _ _ _ _ ((defense_iff _ _ _ _ _ _).mp v).1

theorem Ready.retain (r : Ready T P k Q b B F X G) (l : n ≤ depth T b) :
    M.mem (cut b n) (defense T k Q b X) :=
  (defense_iff _ _ _ _ _ _).mpr
    ⟨(r.region.tree.res r.stem).closed _ (res_self r.stem r.region.tree) _ l,
      r.safe.initial (r.region.tree.sub _ r.stem) l⟩

theorem Ready.has_stem (r : Ready T P k Q b B F X G) :
    M.mem b (defense T k Q b X) :=
  (defense_iff _ _ _ _ _ _).mpr ⟨res_self r.stem r.region.tree,r.safe⟩

theorem Ready.prefix (r : Ready T P k Q b B F X G) (l : depth T g ≤ depth T b) :
    M.mem g (defense T k Q b X) ↔ cut b (depth T g) = g := by
  refine ⟨fun v => forced_prefix r.region.tree ((defense_iff _ _ _ _ _ _).mp v).1 l,?_⟩
  intro h
  exact h ▸ r.retain l

theorem Ready.forced (r : Ready T P k Q b B F X G)
    (v : M.mem g (defense T k Q b X)) (l : depth T g < depth T b) :
    M.mem (read M b (depth T g).v) T.alphabet ∧
    ∀ x, M.mem x T.alphabet →
      (M.mem (snoc g (depth T g) x) (defense T k Q b X) ↔ x = read M b (depth T g).v) := by
  have u := finite_node (T:=T) (r.region.tree.sub _ r.stem)
  have e := u.split (sub_of_le (Sle.mpr l))
  rw [(r.prefix (le_of_lt l)).mp v] at e
  refine ⟨u.2 _ l,fun x h => ?_⟩
  have m : depth T (snoc g (depth T g) x) = S (depth T g) :=
    ((finite_node (T:=T) (r.region.tree.sub _ (r.sub _ v))).snoc_map h).length
  rw [r.prefix (by rw [m]; exact Sle.mpr l),m,e]
  constructor
  · intro j
    have k := congrArg (fun z => read M z (depth T g).v) j
    rw [snoc_last,snoc_last] at k
    exact k.symm
  intro h'
  rw [h']

theorem Ready.below (r : Ready T P k Q b B F X G)
    (v : M.mem g (defense T k Q b X)) (l : depth T b ≤ depth T g) : Below T b g := by
  have z := ((mem_res _ _ _ _).mp ((defense_iff _ _ _ _ _ _).mp v).1).2
  exact z.elim id (fun u => common (Challenge.same (r.region.tree.sub _ r.stem)) u
    (r.region.tree.sub _ r.stem) l)

theorem Ready.after (r : Ready T P k Q b B F X G)
    (v : M.mem g (defense T k Q b X)) (l : depth T b ≤ depth T g)
    (a : M.mem x T.alphabet) :
    M.mem (snoc g (depth T g) x) (defense T k Q b X) ↔
      M.mem (snoc g (depth T g) x) Q ∧ ¬M.mem (snoc g (depth T g) x) X := by
  obtain ⟨u,d⟩ := (defense_iff _ _ _ _ _ _).mp v
  have j := r.region.tree.sub _ (r.sub _ v)
  have e : depth T (snoc g (depth T g) x) = S (depth T g) :=
    ((finite_node (T:=T) j).snoc_map a).length
  rw [defense_iff,residual_move r.region.tree u (r.below v l) a]
  apply and_congr_right
  intro m
  have t : reply k ≤ depth T g := ll (by rw [r.length]; exact le_of_lt (later _)) l
  exact ⟨fun y => y.out (r.region.tree.sub _ m) (by rw [e]; exact ll t (le_of_lt (next _))),
    fun y => d.extend j a y⟩

theorem Ready.out (r : Ready T P k Q b B F X G)
    (v : M.mem g (defense T k Q b X)) (l : depth T b ≤ depth T g) : ¬M.mem g X :=
  ((defense_iff _ _ _ _ _ _).mp v).2.out (r.region.tree.sub _ (r.sub _ v))
    (ll (by rw [r.length]; exact le_of_lt (later k)) l)

theorem Ready.pruned (r : Ready T P k Q b B F X G) : Pruned T (defense T k Q b X) := by
  refine ⟨fun _ v => r.region.tree.sub _ (r.sub _ v),?_,?_,?_⟩
  · have z := r.retain (zle _)
    rwa [cut_zero] at z
  · intro g h n l
    obtain ⟨u,v⟩ := (defense_iff _ _ _ _ _ _).mp h
    exact (defense_iff _ _ _ _ _ _).mpr ⟨(r.region.tree.res r.stem).closed _ u _ l,
      v.initial (r.region.tree.sub _ (r.sub _ h)) l⟩
  intro g h
  rcases split_lt (depth T g) (depth T b) with l|l
  · obtain ⟨a,t⟩ := r.forced h l
    exact ⟨_,a,(t _ a).mpr rfl⟩
  obtain ⟨x,u,e⟩ := r.region.stable.some_out (f:=g) (r.sub _ h) (r.out h l)
  exact ⟨x,u.1,(r.after h l u.1).mpr ⟨u.2,e⟩⟩

end IU8111DC.TreeGame.Challenge.Positive
