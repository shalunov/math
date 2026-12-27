import I8111Second

/-! If no certified answer cone occurs along the raw path then no prefix from reply onward enters the False attractor. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.One
universe u
variable {M : Model.{u}}
open Classical Phase Reachability
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T : Tree M} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}
variable {E K V' Z : M.obj}


def target (c : ClosedPayoff T P) (k : N M) (s : M.obj) := goal T P k (headTable c k s)

theorem Adheres.drop (d : Adheres c k L K s p) (o : Zero.Ordered T L)
    (a : ¬Hits M (target c k s) p) (l : reply k ≤ n)
    (v : M.mem (cut p n) (zone T (target c k s))) :
    Lower M (zone T (target c k s)) (ranks T (target c k s)) (cut p n) (cut p (S n)) := by
  have b : ¬M.mem (cut p n) (target c k s) := fun h => a ⟨_,h⟩
  rw [← path_child d.path n]
  by_cases r : Turn False n
  · have t := advance_spec (H:=target c k s) o (d.path.2 n) (by rwa [d.path.depth_eq])
    have u := d.use l r (x:=advance T L (target c k s) (cut p n)) (by
      unfold target at a v ⊢
      dsimp only [route]
      rw [ite_eq_right (not_seen d.path a n),ite_eq_left v]) t.1
    rw [u]
    exact t.2 v b
  have w : ¬Turn False (depth T (cut p n)) := by rwa [d.path.depth_eq]
  obtain ⟨_,_,j⟩ := stable T (target c k s)
  exact ((j.lower v b).resolve_left (fun h => w h.1)).2 _ (path_option d.path n)

theorem Adheres.outside (d : Adheres c k L K s p) (o : Zero.Ordered T L)
    (a : ¬Hits M (target c k s) p) (l : reply k ≤ n) :
    ¬M.mem (cut p n) (zone T (target c k s)) := by
  intro b
  let X := zone T (target c k s)
  let G := ranks T (target c k s)
  have all (i : N M) : M.mem (cut p (plus n i)) X := by
    apply D.ind (r:=fun j => M.mem (cut p (plus n j)) X) _ _ _ i
    · exact (cutD (V.const _) ((Num.const _).add (Num.norm (V.root M)))).mem (V.const _)
    · rwa [p0]
    intro j h
    rw [ps]
    exact (d.drop o a (ll l (leP n j)) h).1
  apply Reach.no_descent (f:=fun i => read M (Zero.ranks M G p n) i.v)
    ((V.const _).rd (Num.norm (V.root M)).v)
  intro i
  rw [Zero.ranks_get,Zero.ranks_get,ps]
  exact (d.drop o a (ll l (leP n i)) (all i)).2

theorem Adheres.via (d : Adheres c k L K s p)
    (b : Frame T P k (headTable c k s) y p) (l : finish k ≤ n)
    (w : Place T P k y p n) (r : Turn False n)
    (e : route T P k L K (headTable c k s) (window c k s n) (cut p n) =
      raw M (window c k s n) (resume T k y (cut p n))) :
    read M p n.v = raw M s (cut (weave T k y p) n) := by
  have t : M.mem (cut (weave T k y p) n) (turns (arena c k) False (S n).v) := by
    rw [turns_iff,show depth (arena c k) _ = n from (show Run T P k n (cut (weave T k y p) n) from w).1.length]
    exact ⟨Run.node w,r,next _⟩
  rw [b.truncate,Phase.raw,window,trim_get _ t] at e
  have a := b.own d.strategy l w r
  apply d.use (ll (le_of_lt (later _)) l) r e
  exact ⟨a.1,by rw [d.path.depth_eq]; exact (b.replyAt.1.state (refl _)).1.sub _ a.2.1⟩

end IU8111DC.TreeGame.Challenge.One
