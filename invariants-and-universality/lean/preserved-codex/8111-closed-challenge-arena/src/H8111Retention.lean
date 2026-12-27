import H8111Arena

/-! Internal induction controls an arbitrary interval of ordinary half-turns, before or after the challenge. -/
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


theorem Run.adjacent (a : Run T U k n z) (w : m < n) :
    Below T (plain z m) (plain z (S m)) := by
  have u : Agrees (cut z (S m)) z (S m) := fun _ t => cut_get _ t
  have h := (a.shorten (Sle.mpr w)).forward (le_of_lt (next m))
  rwa [agree_plain u (le_of_lt (next m)),agree_plain u (refl _)] at h

theorem Run.propagate (a : Run T U k n z) (r : Pruned T R)
    (v : carried T z l = residual T R (plain z l))
    (ord : ∀ i, l ≤ i → i < n → i ≠ ask k ∧ i ≠ reply k)
    (lo : l ≤ m) (hi : m ≤ n) : carried T z m = residual T R (plain z m) := by
  apply D.ind (r:=fun i => l ≤ i → i ≤ n → carried T z i = residual T R (plain z i)) _ _ _ m lo hi
  · let j := Num.norm (V.root M)
    exact ((Num.const l).le j).imp ((j.le (Num.const n)).imp
      ((carriedD T (V.const z) j).eq (resD T (V.const R) (plainD (V.const z) j))))
  · intro t _
    have u := anti t (zle _)
    exact u ▸ v
  intro i ih w e
  rcases w with w|w
  · exact w ▸ v
  have b := ltS.mp w
  have t := Sle.mp e
  obtain ⟨d,g⟩ := ord i b t
  rw [(a.rule t).2.2.2 d g,ih b (le_of_lt t)]
  exact res_nested r.sub (a.projected e) (a.adjacent t)

theorem Run.before (a : Run T U k n z) (w : m ≤ n) (l : m ≤ ask k) :
    carried T z m = residual T T.nodes (plain z m) := by
  have e := a.shorten w
  have u : Agrees (cut z m) z m := fun _ t => cut_get _ t
  rw [← agree_carried u T (refl _),← agree_plain u (refl _)]
  apply e.propagate (full_pruned T) _ _ (zle _) (refl _)
  · rw [carried_zero,plain_zero,res_root]
  intro i _ t
  exact ⟨ne_of_lt (tll t l),ne_of_lt (trans (tll t l) (earlier k))⟩

theorem Run.after (a : Run T U k n z) (w : m ≤ n) (l : finish k ≤ m) :
    carried T z m = residual T (carried T z (finish k)) (plain z m) := by
  have v := a.state (ll l w)
  apply a.propagate v.1 (confined v.2.2).symm _ l w
  intro i u _
  exact ⟨fun h => ne_of_lt (tll (trans (earlier k) (later k)) u) h.symm,
    fun h => ne_of_lt (tll (later k) u) h.symm⟩

theorem Run.question (a : Run T U k n z) (w : reply k ≤ n) :
    Second T (plain z (reply k)) (carried T z (ask k)) (carried T z (reply k)) :=
  (a.rule (Sle.mp w)).2.1 rfl

theorem Run.answer (a : Run T U k n z) (w : finish k ≤ n) :
    Answer T U (carried T z (reply k)) (plain z (finish k)) (carried T z (finish k)) :=
  (a.rule (Sle.mp w)).2.2.1 rfl

theorem Run.retained (a : Run T U k n z) (w : finish k ≤ n) :
    M.mem (plain z n) (carried T z (finish k)) := by
  have e := (a.state (refl n)).2.1
  rw [a.after (refl n) w] at e
  exact res_sub _ _ _ _ e

theorem follows_certificate (c : ClosedPayoff T U) (v : Path (arena c k) p) :
    Body T (carried T p (finish k)) (project M (projectionGraph T U k) p) := by
  have b := projected_path c v
  have e : Agrees (cut p (finish k)) p (finish k) := fun _ t => cut_get _ t
  have h := ((path_run c v _).state (refl (finish k)))
  rw [agree_carried e T (refl _),agree_plain e (refl _)] at h
  refine ⟨b,fun i => ?_⟩
  rcases total (finish k) i with t|t
  · have u : Agrees (cut p i) p i := fun _ t => cut_get _ t
    have j := (path_run c v i).retained t
    rw [agree_plain u (refl _),agree_carried u T t] at j
    rw [path_prefix c v]
    exact j
  have d := h.1.closed _ h.2.1 i (by rw [← path_prefix c v,b.depth_eq]; exact le_of_lt t)
  rwa [← path_prefix c v,b.1.cut_cut (down _) (le_of_lt t)] at d

end IU8111DC.TreeGame.Challenge
