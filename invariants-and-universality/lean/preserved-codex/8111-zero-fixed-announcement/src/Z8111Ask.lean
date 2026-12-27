import R8111Result

/-! Read the original shell inverse on a legal ask prefix and evaluate the first player’s actual strategy there. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Fixed
universe u
variable {M : Model.{u}}
open Classical
open Reachability
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {b e : Γ → M.obj} {i j : Γ → N M}
variable {T L : Tree M} {B F G H P Q R U W X a f g h p s t w x y z : M.obj} {k n m l : N M}
variable {c : ClosedPayoff T P}


structure Announcement (c : ClosedPayoff T P) (k : N M) (s g z a Q w f : M.obj) : Prop where
  prefix_node : M.mem g T.nodes
  prefix_length : depth T g = ask k
  inverse : read M (inverseGraph T k) g = z
  canonical_node : z = canonical T g
  domain : M.mem z (turns (arena c k) True M.omega)
  length : depth (arena c k) z = ask k
  projects : read M (projectionGraph T P k) z = g
  plain_node : plain z (ask k) = g
  retained : carried T z (ask k) = residual T T.nodes g
  chosen : read M s z = M.ordered a Q
  legal : M.mem a T.alphabet
  announced : M.sub Q T.nodes
  successor : w = snoc z (ask k) (M.ordered a Q)
  next_node : M.mem w (arena c k).nodes
  next_length : depth (arena c k) w = reply k
  next_plain : plain w (reply k) = f
  next_projects : read M (projectionGraph T P k) w = f
  next_carried : carried T w (reply k) = Q
  stem : f = snoc g (ask k) a
  stem_length : depth T f = reply k
  stem_legal : M.mem f (carried T z (ask k))
  second : Second T f (carried T z (ask k)) Q

theorem announce (sh : Shell T P k (arena c k)) (v : Strategy (arena c k) True s)
    (u : M.mem g T.nodes) (d : depth T g = ask k) :
    ∃ z a Q w f, Announcement c k s g z a Q w f := by
  let z := read M (inverseGraph T k) g
  have b : M.mem g (slice T (ev k)) := (slice_iff _ _ _).mpr ⟨u,by rw [d]; exact refl _⟩
  have o : M.mem z (arena c k).nodes := ((slice_iff _ _ _).mp (sh.fixes.backward.2 _ b)).1
  have l : depth (arena c k) z = ask k := (sh.fixes.length _ b).trans d
  have dom : M.mem z (turns (arena c k) True M.omega) := by
    rw [turns_iff,l]
    exact ⟨o,ask_turn k,(ask k).ok⟩
  have pro : read M (projectionGraph T P k) z = g := sh.fixes.left _ b
  have run := (arena_iff c k z).mp o
  rw [l] at run
  have pl : plain z (ask k) = g := (project_read run).symm.trans pro
  have lab : carried T z (ask k) = residual T T.nodes g := by
    rw [sh.labels _ o (ask k) (by rw [l]; exact refl _) (refl _),pl]
  have opt := v.1.2 z dom
  rw [sh.letters] at opt
  obtain ⟨a,Q,ha,hQ,r⟩ := (letter _ _).mp opt
  let w := snoc z (ask k) (M.ordered a Q)
  let f := snoc g (ask k) a
  have e := v.2 _ dom
  rw [l,r] at e
  have t := sh.transitions _ o a Q
  dsimp only at t
  rw [l,pl,rule_ask] at t
  obtain ⟨_,hf,sec⟩ := t.mp e
  have len : depth (arena c k) w = reply k :=
    (run.1.snoc_map (pair_letter ha hQ)).length
  have root : depth T f = reply k := by
    have q := finite_node (T:=T) u
    rw [d] at q
    exact (q.snoc_map ha).length
  have next : plain w (reply k) = f := by
    unfold w reply
    change plain _ (S (ask k)) = _
    rw [plain_snoc run.1 ha hQ,pl]
  have ext := (arena_iff c k w).mp e
  rw [len] at ext
  refine ⟨z,a,Q,w,f,u,d,rfl,sh.canonicalAt _ b,dom,l,pro,pl,lab,r,ha,hQ,rfl,e,len,
    next,(project_read ext).trans next,?_,rfl,root,hf,sec⟩
  change carried T (snoc z (ask k) (M.ordered a Q)) (S (ask k)) = Q
  rw [carried_s,snoc_last,snd_pair]

end IU8111DC.TreeGame.Challenge.Fixed
