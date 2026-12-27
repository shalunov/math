import P8111Pruning

/-! The finish stem has even length. The reacher therefore moves first locally, and its safe complement is a genuine Second subtree. -/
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


theorem finish_even (k : N M) : finish k = ev (S k) := (evS _).symm

theorem finish_true (k : N M) : Turn True (finish k) := by
  rw [finish_even,turn_even]
  trivial

theorem Ready.parity (r : Ready T P k Q b B F X G) (i : N M) :
    (Turn True (plus (depth T b) i) ↔ Turn True i) ∧
    (Turn False (plus (depth T b) i) ↔ Turn False i) := by
  have h : firstSide (depth T b) = True :=
    propext (iff_of_true (by rw [firstSide,r.length]; exact finish_true _) trivial)
  have e := Reachability.local_turn (depth T b) i
  have v := Reachability.other_turn (depth T b) i
  rw [h] at e v
  rw [show (¬True) = False from propext (iff_of_false (fun x => x trivial) id)] at v
  exact ⟨e,v⟩

theorem Ready.all (r : Ready T P k Q b B F X G)
    (v : M.mem g (defense T k Q b X)) (l : depth T b ≤ depth T g)
    (e : Turn True (depth T g)) (a : M.mem x T.alphabet) :
    M.mem (snoc g (depth T g) x) (defense T k Q b X) ↔ M.mem (snoc g (depth T g) x) Q := by
  rw [r.after v l a]
  exact ⟨And.left,fun h => ⟨h,r.region.stable.all_out (f:=g) (x:=x)
    (r.sub _ v) (r.out v l) e ⟨a,h⟩⟩⟩

theorem Ready.second (r : Ready T P k Q b B F X G) : Second T b Q (defense T k Q b X) := by
  refine ⟨r.pruned,r.has_stem,fun _ v => ((defense_iff _ _ _ _ _ _).mp v).1,?_⟩
  intro g v u i l e x a h
  have j : Turn True (depth T g) := by rw [l]; exact (r.parity i).1.mpr e
  exact (r.all v u.1 j a).mpr h

theorem Ready.payoff (r : Ready T P k Q b B F X G) (cl : ClosedPayoff T P)
    (v : Body T (defense T k Q b X) p) : M.mem p P := by
  apply not_not.mp
  intro bad
  obtain ⟨n,j,d⟩ := long_miss cl v.1 bad (reply k)
  have u := v.2 n
  have m := r.region.hit (r.sub _ u) ((missing_iff T P _).mpr ⟨v.1.2 _,d⟩)
  exact ((defense_iff _ _ _ _ _ _).mp u).2.out (v.1.2 n) (by rwa [v.1.depth_eq]) m

theorem Ready.success (r : Ready T P k Q b B F X G) (cl : ClosedPayoff T P) :
    Success T P Q b (defense T k Q b X) :=
  ⟨r.second,fun _ v => r.payoff cl v⟩

theorem Ready.body (r : Ready T P k Q b B F X G) (cl : ClosedPayoff T P)
    (v : Body T (defense T k Q b X) p) :
    Body T Q p ∧ cut p (finish k) = b ∧ M.mem p P := by
  have l : Body T (residual T Q b) p := ⟨v.1,fun n => r.second.2.2.1 _ (v.2 n)⟩
  obtain ⟨u,t⟩ := (body_res (r.region.tree.sub _ r.stem) Q p).mp l
  rw [r.length] at t
  exact ⟨u,t,r.payoff cl v⟩

end IU8111DC.TreeGame.Challenge.Positive
